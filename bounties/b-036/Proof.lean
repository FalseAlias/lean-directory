import AmmMath.TickMath

namespace AmmMath.TickMath

private theorem factors_le' : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by
  intro p hp
  simp only [FACTORS, List.mem_cons, List.not_mem_nil, or_false] at hp
  unfold Q64
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (subst h; simp only; omega)

private theorem mulShift_le_self' (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

private theorem div_add_div_le (a b q : Nat) (hq : 0 < q) : a / q + b / q ≤ (a + b) / q := by
  apply (Nat.le_div_iff_mul_le hq).2
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self a q) (Nat.div_mul_le_self b q)

private theorem mulShift_add_ge (r' d c : Nat) :
    mulShift r' c + mulShift d c ≤ mulShift (r' + d) c := by
  unfold mulShift
  rw [Nat.add_mul]
  exact div_add_div_le (r' * c) (d * c) Q64 (by unfold Q64; omega)

private theorem mulShift_mono' (r r' c : Nat) (h : r ≤ r') : mulShift r c ≤ mulShift r' c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

private theorem applyBits_gap (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (r r' d : Nat) (h : r' + d ≤ r) :
    applyBits a l r' + applyAll l d ≤ applyBits a l r := by
  induction l generalizing r r' d with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, applyAll]
    apply ih hrest
    split
    · exact Nat.le_trans (mulShift_add_ge r' d c) (mulShift_mono' _ _ c h)
    · exact Nat.le_trans (Nat.add_le_add_left (mulShift_le_self' d c hc) r') h

private theorem applyBits_congr (a b : Nat) (l : List (Nat × Nat))
    (h : ∀ p ∈ l, a.testBit p.1 = b.testBit p.1) (r : Nat) :
    applyBits a l r = applyBits b l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = b.testBit i := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = b.testBit q.1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, hi]
    exact ih hrest _

private theorem applyBits_append (a : Nat) (l1 l2 : List (Nat × Nat)) (r : Nat) :
    applyBits a (l1 ++ l2) r = applyBits a l2 (applyBits a l1 r) := by
  induction l1 generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, applyBits]
    exact ih _

private theorem applyBits_all_true (a : Nat) (l : List (Nat × Nat))
    (h : ∀ p ∈ l, a.testBit p.1 = true) (r : Nat) :
    applyBits a l r = applyAll l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = true := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = true :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, applyAll, hi, ite_true]
    exact ih hrest _

private theorem applyBits_all_false (a : Nat) (l : List (Nat × Nat))
    (h : ∀ p ∈ l, a.testBit p.1 = false) (r : Nat) :
    applyBits a l r = r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = false := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = false :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, hi, Bool.false_eq_true, ite_false]
    exact ih hrest _

private theorem testBit_eq_mod_two (a i : Nat) :
    a.testBit i = decide ((a / 2 ^ i) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have hmod : (a / 2 ^ i) % 2 = 0 ∨ (a / 2 ^ i) % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

private theorem mod_pow_of_trailing_ones : ∀ (k a : Nat),
    (∀ i < k, a.testBit i = true) → a % 2 ^ k = 2 ^ k - 1
  | 0, a, _ => by simp [Nat.mod_one]
  | k + 1, a, h => by
    have h0 : a.testBit 0 = true := h 0 (Nat.zero_lt_succ k)
    have ha0 : a % 2 = 1 := by
      rw [testBit_eq_mod_two, Nat.pow_zero, Nat.div_one] at h0
      exact of_decide_eq_true h0
    have hrec : (a / 2) % 2 ^ k = 2 ^ k - 1 := by
      apply mod_pow_of_trailing_ones k (a / 2)
      intro i hi
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rw [Nat.testBit_succ] at this
      exact this
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    have hmod : a % 2 ^ (k + 1) = a % 2 + 2 * ((a / 2) % 2 ^ k) := by
      rw [Nat.pow_succ', Nat.mod_mul]
    rw [hmod, ha0, hrec, Nat.pow_succ']
    omega

private theorem testBit_add_one_of_trailing_ones (a k : Nat)
    (hlo : ∀ i < k, a.testBit i = true) (hk : a.testBit k = false) :
    (∀ i < k, (a + 1).testBit i = false) ∧
    (a + 1).testBit k = true ∧
    (∀ i, k < i → (a + 1).testBit i = a.testBit i) := by
  have hmod : a % 2 ^ k = 2 ^ k - 1 := mod_pow_of_trailing_ones k a hlo
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have ha_eq : a = 2 ^ k * (a / 2 ^ k) + (2 ^ k - 1) := by
    have := Nat.div_add_mod a (2 ^ k)
    omega
  have ha1_eq : a + 1 = 2 ^ k * (a / 2 ^ k + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hq_even : (a / 2 ^ k) % 2 = 0 := by
    rw [testBit_eq_mod_two] at hk
    have hne : (a / 2 ^ k) % 2 ≠ 1 := of_decide_eq_false hk
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [testBit_eq_mod_two]
    have hsub : k = i + (k - i) := (Nat.add_sub_of_le (Nat.le_of_lt hi)).symm
    have h2 : 2 ∣ 2 ^ (k - i) := by
      have : k - i = (k - i - 1) + 1 := by omega
      rw [this, Nat.pow_succ']
      exact Nat.dvd_mul_right 2 _
    obtain ⟨m, hm⟩ := h2
    have hpowk : 2 ^ k = 2 ^ i * (2 * m) := by
      conv => lhs; rw [hsub]
      rw [Nat.pow_add, hm]
    have hdiv : (a + 1) / 2 ^ i = 2 * (m * (a / 2 ^ k + 1)) := by
      rw [ha1_eq, hpowk, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i), Nat.mul_assoc]
    rw [hdiv]
    have : 2 * (m * (a / 2 ^ k + 1)) % 2 = 0 := by omega
    simp [this]
  · rw [testBit_eq_mod_two, ha1_eq, Nat.mul_div_cancel_left _ hpow]
    have : (a / 2 ^ k + 1) % 2 = 1 := by omega
    simp [this]
  · intro i hi
    rw [testBit_eq_mod_two, testBit_eq_mod_two]
    have hsub : i = k + (i - k) := (Nat.add_sub_of_le (Nat.le_of_lt hi)).symm
    have hdiv1 : (a + 1) / 2 ^ i = (a / 2 ^ k + 1) / 2 ^ (i - k) := by
      conv => lhs; rw [ha1_eq, hsub]
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ hpow]
    have hdiv2 : a / 2 ^ i = (a / 2 ^ k) / 2 ^ (i - k) := by
      conv => lhs; rw [hsub]
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
    rw [hdiv1, hdiv2]
    have hstep : (a / 2 ^ k + 1) / 2 = (a / 2 ^ k) / 2 := by omega
    have hpow2 : i - k = 1 + (i - k - 1) := by omega
    conv => lhs; rw [hpow2]
    conv => rhs; rw [hpow2]
    rw [Nat.pow_add, Nat.pow_one, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hstep]

private theorem exists_zero_bit_aux (a : Nat) : ∀ n,
    (∀ i < n, a.testBit i = true) ∨
    (∃ k < n, (∀ i < k, a.testBit i = true) ∧ a.testBit k = false)
  | 0 => Or.inl (fun _ h => absurd h (Nat.not_lt_zero _))
  | n + 1 =>
    match exists_zero_bit_aux a n with
    | Or.inr ⟨k, hk, hlo, hzero⟩ => Or.inr ⟨k, Nat.lt_succ_of_lt hk, hlo, hzero⟩
    | Or.inl hall =>
      match htn : a.testBit n with
      | false => Or.inr ⟨n, Nat.lt_succ_self n, hall, htn⟩
      | true =>
        Or.inl fun i hi =>
          if hlt : i < n then hall i hlt
          else by
            have heq : i = n := by omega
            subst heq
            exact htn

private theorem exists_zero_bit_lt_19 (a : Nat) (ha : a < 2 ^ 19 - 1) :
    ∃ k < 19, (∀ i < k, a.testBit i = true) ∧ a.testBit k = false := by
  match exists_zero_bit_aux a 19 with
  | Or.inr h => exact h
  | Or.inl hall =>
    have hmod := mod_pow_of_trailing_ones 19 a hall
    have hlt : a < 2 ^ 19 := by omega
    rw [Nat.mod_eq_of_lt hlt] at hmod
    omega

private def rBefore (k : Nat) : Nat :=
  if k = 0 then Q64 else applyAll (FACTORS.take (k - 1)) BIT0_FACTOR

private def rAfter (k : Nat) : Nat :=
  if k = 0 then BIT0_FACTOR
  else mulShift Q64 (FACTORS.getD (k - 1) (0, 0)).2

private def gapAt (k : Nat) : Nat :=
  applyAll (FACTORS.drop k) (rBefore k - rAfter k)

private theorem gap_ok (k : Nat) (hk : k < 19) :
    rAfter k ≤ rBefore k ∧ 0 < gapAt k := by
  match k, hk with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide
  | 8, _ => decide
  | 9, _ => decide
  | 10, _ => decide
  | 11, _ => decide
  | 12, _ => decide
  | 13, _ => decide
  | 14, _ => decide
  | 15, _ => decide
  | 16, _ => decide
  | 17, _ => decide
  | 18, _ => decide
  | _ + 19, hk => omega

private theorem drop_idx_gt (j : Nat) (hj : j < 19) :
    ∀ q ∈ FACTORS.drop j, j < q.1 := by
  match j, hj with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide
  | 8, _ => decide
  | 9, _ => decide
  | 10, _ => decide
  | 11, _ => decide
  | 12, _ => decide
  | 13, _ => decide
  | 14, _ => decide
  | 15, _ => decide
  | 16, _ => decide
  | 17, _ => decide
  | 18, _ => decide
  | _ + 19, hj => omega

private theorem take_split_factors (m : Nat) (hm : m < 18) :
    FACTORS.take (m + 1) = FACTORS.take m ++ [FACTORS.getD m (0, 0)] ∧
    (FACTORS.getD m (0, 0)).1 = m + 1 ∧
    (∀ p ∈ FACTORS.take m, p.1 < m + 1) := by
  match m, hm with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide
  | 8, _ => decide
  | 9, _ => decide
  | 10, _ => decide
  | 11, _ => decide
  | 12, _ => decide
  | 13, _ => decide
  | 14, _ => decide
  | 15, _ => decide
  | 16, _ => decide
  | 17, _ => decide
  | _ + 18, hm => omega

private theorem ratioAtAbsTick_succ_lt (a : Nat) (ha : a < 2 ^ 19 - 1) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  obtain ⟨k, hk19, hlo, hk⟩ := exists_zero_bit_lt_19 a ha
  obtain ⟨hlo1, hk1, hhi1⟩ := testBit_add_one_of_trailing_ones a k hlo hk
  obtain ⟨hle_k, hgap_k⟩ := gap_ok k hk19
  have hdrop_le : ∀ p ∈ FACTORS.drop k, p.2 ≤ Q64 := fun p hp =>
    factors_le' p (List.mem_of_mem_drop hp)
  have hsplit : FACTORS = FACTORS.take k ++ FACTORS.drop k := (List.take_append_drop k FACTORS).symm
  have hhi_eq : ∀ p ∈ FACTORS.drop k, (a + 1).testBit p.1 = a.testBit p.1 :=
    fun p hp => hhi1 p.1 (drop_idx_gt k hk19 p hp)
  have hprefix_a : applyBits a (FACTORS.take k) (if a.testBit 0 then BIT0_FACTOR else Q64) = rBefore k := by
    cases k with
    | zero =>
      simp [hk, rBefore, applyBits]
    | succ m =>
      have h0 : a.testBit 0 = true := hlo 0 (Nat.zero_lt_succ m)
      obtain ⟨htake_split, hfst, hlt_take⟩ := take_split_factors m (by omega)
      simp only [h0, ite_true]
      rw [htake_split, applyBits_append]
      rw [applyBits_all_true a (FACTORS.take m) (fun p hp => hlo p.1 (hlt_take p hp))]
      simp only [applyBits, hfst, hk, Bool.false_eq_true, ite_false, rBefore, Nat.add_sub_cancel, Nat.succ_ne_zero]
  have hprefix_a1 : applyBits (a + 1) (FACTORS.take k) (if (a + 1).testBit 0 then BIT0_FACTOR else Q64) = rAfter k := by
    cases k with
    | zero =>
      simp [hk1, rAfter, applyBits]
    | succ m =>
      have h0 : (a + 1).testBit 0 = false := hlo1 0 (Nat.zero_lt_succ m)
      obtain ⟨htake_split, hfst, hlt_take⟩ := take_split_factors m (by omega)
      simp only [h0, Bool.false_eq_true, ite_false]
      rw [htake_split, applyBits_append]
      rw [applyBits_all_false (a + 1) (FACTORS.take m) (fun p hp => hlo1 p.1 (hlt_take p hp))]
      simp only [applyBits, hfst, hk1, ite_true, rAfter, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
  unfold ratioAtAbsTick
  rw [hsplit, applyBits_append, applyBits_append, hprefix_a, hprefix_a1]
  rw [applyBits_congr (a + 1) a (FACTORS.drop k) hhi_eq]
  have hgap := applyBits_gap a (FACTORS.drop k) hdrop_le (rBefore k) (rAfter k) (rBefore k - rAfter k)
    (by omega)
  unfold gapAt at hgap_k
  omega

private theorem ratioAtAbsTick_strictAnti {a b : Nat} (hab : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep : ratioAtAbsTick (b + 1) < ratioAtAbsTick b :=
      ratioAtAbsTick_succ_lt b (by omega)
    by_cases heq : a = b
    · subst heq; exact hstep
    · exact Nat.lt_trans hstep (ih (by omega) (by omega))

end AmmMath.TickMath

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  by_cases ht' : t' ≤ 0
  · have ht : t ≤ 0 := by omega
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ratioAtAbsTick_strictAnti (by omega) (by omega)
  · by_cases ht : t ≤ 0
    · have ht'_pos : 0 < t' := by omega
      have h1 : sqrtPriceAtTick t ≤ Q64 := (sqrt_price_at_tick_well_defined t).2.2.2.1 ht
      have hr'_le : ratioAtAbsTick t'.natAbs ≤ BIT0_FACTOR := by
        by_cases h1eq : t'.natAbs = 1
        · rw [h1eq]; decide
        · have := ratioAtAbsTick_strictAnti (a := 1) (b := t'.natAbs) (by omega) (by omega)
          have hr1 : ratioAtAbsTick 1 = BIT0_FACTOR := rfl
          omega
      have hr'_pos : 0 < ratioAtAbsTick t'.natAbs := (sqrt_price_at_tick_well_defined t').1
      have h2 : Q64 < U128_MAX / ratioAtAbsTick t'.natAbs := by
        apply (Nat.lt_div_iff_mul_lt hr'_pos).2
        have hmul : (Q64 + 1) * ratioAtAbsTick t'.natAbs ≤ (Q64 + 1) * BIT0_FACTOR :=
          Nat.mul_le_mul_left _ hr'_le
        have hbound : (Q64 + 1) * BIT0_FACTOR ≤ U128_MAX := by decide
        have : Q64 * ratioAtAbsTick t'.natAbs + ratioAtAbsTick t'.natAbs ≤ U128_MAX := by
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        omega
      unfold sqrtPriceAtTick at h1 ⊢
      rw [ite_eq_left ht'_pos]
      rw [ite_eq_right (by omega)] at h1 ⊢
      omega
    · have ht_pos : 0 < t := by omega
      have ht'_pos : 0 < t' := by omega
      unfold sqrtPriceAtTick
      rw [ite_eq_left ht_pos, ite_eq_left ht'_pos]
      have hlt_r : ratioAtAbsTick t'.natAbs < ratioAtAbsTick t.natAbs :=
        ratioAtAbsTick_strictAnti (by omega) (by omega)
      have hr_pos : 0 < ratioAtAbsTick t.natAbs := (sqrt_price_at_tick_well_defined t).1
      have hr'_pos : 0 < ratioAtAbsTick t'.natAbs := (sqrt_price_at_tick_well_defined t').1
      have hr_le : ratioAtAbsTick t.natAbs ≤ BIT0_FACTOR := by
        by_cases h1eq : t.natAbs = 1
        · rw [h1eq]; decide
        · have := ratioAtAbsTick_strictAnti (a := 1) (b := t.natAbs) (by omega) (by omega)
          have hr1 : ratioAtAbsTick 1 = BIT0_FACTOR := rfl
          omega
      have hq_gt : ratioAtAbsTick t.natAbs < U128_MAX / ratioAtAbsTick t.natAbs := by
        have hq : Q64 ≤ U128_MAX / ratioAtAbsTick t.natAbs := by
          apply (Nat.le_div_iff_mul_le hr_pos).2
          have hmul : Q64 * ratioAtAbsTick t.natAbs ≤ Q64 * BIT0_FACTOR :=
            Nat.mul_le_mul_left _ hr_le
          have hbound : Q64 * BIT0_FACTOR ≤ U128_MAX := by decide
          omega
        have hbf : BIT0_FACTOR < Q64 := by decide
        omega
      apply (Nat.lt_div_iff_mul_lt hr'_pos).2
      have hdiv_le : (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t.natAbs ≤ U128_MAX :=
        Nat.div_mul_le_self _ _
      have hr'_le_pred : ratioAtAbsTick t'.natAbs + 1 ≤ ratioAtAbsTick t.natAbs := by omega
      have hstep : (U128_MAX / ratioAtAbsTick t.natAbs + 1) * ratioAtAbsTick t'.natAbs ≤
          (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t.natAbs := by
        have h1 : (U128_MAX / ratioAtAbsTick t.natAbs) * (ratioAtAbsTick t'.natAbs + 1) ≤
            (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t.natAbs :=
          Nat.mul_le_mul_left _ hr'_le_pred
        rw [Nat.add_mul, Nat.one_mul]
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      rw [Nat.add_mul, Nat.one_mul] at hstep
      omega
