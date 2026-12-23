import LeanGuard

namespace LeanGuard

private theorem uint8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b := by
  cases b with
  | ofBitVec bv =>
    simp [UInt8.ofNat, UInt8.toNat]

private theorem decCompact_eq_some {b r : Bytes} {n : Nat}
    (h : decCompact b = some (n, r)) : b = encCompact n ++ r := by
  cases b with
  | nil => simp [decCompact] at h
  | cons b0 r0 =>
    simp only [decCompact] at h
    by_cases h0 : b0 < 0x80
    · simp only [h0, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h0n : b0.toNat < 0x80 := h0
      simp only [encCompact, h0n, ite_true, uint8_ofNat_toNat, List.singleton_append]
    · simp only [h0, ite_false] at h
      cases r0 with
      | nil => simp at h
      | cons b1 r1 =>
        by_cases h1 : b1 < 0x80
        · simp only [h1, ite_true] at h
          by_cases h1z : b1 = 0
          · simp [h1z] at h
          · simp only [h1z, ite_false, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h0ge : 128 ≤ b0.toNat := by
              have : ¬ (b0.toNat < 128) := h0
              omega
            have h0lt : b0.toNat < 256 := b0.toNat_lt
            have h1pos : 0 < b1.toNat := by
              have : b1.toNat ≠ 0 := fun hz => h1z (by rw [← uint8_ofNat_toNat b1, hz]; rfl)
              omega
            have h1lt : b1.toNat < 128 := h1
            have hnge : ¬ (b0.toNat - 0x80 + 128 * b1.toNat < 0x80) := by omega
            have hnlt : b0.toNat - 0x80 + 128 * b1.toNat < 0x4000 := by omega
            have hmod : (b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128 = b0.toNat := by omega
            have hdiv : (b0.toNat - 0x80 + 128 * b1.toNat) / 128 = b1.toNat := by omega
            simp only [encCompact, hnge, hnlt, ite_false, ite_true, hmod, hdiv,
              uint8_ofNat_toNat, List.cons_append, List.nil_append]
        · simp only [h1, ite_false] at h
          cases r1 with
          | nil => simp at h
          | cons b2 r2 =>
            by_cases h2 : b2 = 0 ∨ b2 > 3
            · simp [h2] at h
            · simp only [h2, ite_false, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have h0ge : 128 ≤ b0.toNat := by
                have : ¬ (b0.toNat < 128) := h0
                omega
              have h0lt : b0.toNat < 256 := b0.toNat_lt
              have h1ge : 128 ≤ b1.toNat := by
                have : ¬ (b1.toNat < 128) := h1
                omega
              have h1lt : b1.toNat < 256 := b1.toNat_lt
              have h2pos : 0 < b2.toNat := by
                have hne : b2 ≠ 0 := fun hz => h2 (Or.inl hz)
                have : b2.toNat ≠ 0 := fun hz => hne (by rw [← uint8_ofNat_toNat b2, hz]; rfl)
                omega
              have h2le : b2.toNat ≤ 3 := by
                have hng : ¬ (b2 > 3) := fun hg => h2 (Or.inr hg)
                have : ¬ (3 < b2.toNat) := hng
                omega
              have hnge1 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x80) := by omega
              have hnge2 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x4000) := by omega
              have hm0 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 128 + 128 = b0.toNat := by omega
              have hm1 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 128 % 128 + 128 = b1.toNat := by omega
              have hm2 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 16384 = b2.toNat := by omega
              simp only [encCompact, hnge1, hnge2, ite_false, hm0, hm1, hm2,
                uint8_ofNat_toNat, List.cons_append, List.nil_append]

private theorem takeN_eq_some {w : Nat} {bs k r : Bytes}
    (h : takeN w bs = some (k, r)) : k.length = w ∧ bs = k ++ r := by
  simp only [takeN] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [List.length_take, Nat.min_eq_left ‹_›], (List.take_append_drop w bs).symm⟩
  · contradiction

private theorem readLE1_eq_some {bs r : Bytes} {v : Nat}
    (h : readLE 1 bs = some (v, r)) : bs = [UInt8.ofNat v] ++ r := by
  simp only [readLE, Option.map_eq_some_iff] at h
  obtain ⟨⟨k, r'⟩, htake, heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  obtain ⟨hlen, hbs⟩ := takeN_eq_some htake
  cases k with
  | nil => simp at hlen
  | cons b0 t =>
    cases t with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [decLE, Nat.mul_zero, Nat.add_zero, uint8_ofNat_toNat]
      exact hbs

private theorem readKeys_eq_some : ∀ {n : Nat} {r r' : Bytes} {ks : List Pubkey},
    readKeys n r = some (ks, r') → ks.length = n ∧ r = ks.flatten ++ r'
  | 0, r, r', ks, h => by
    simp only [readKeys, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | n + 1, r, r', ks, h => by
    simp only [readKeys, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨k, r1⟩, htake, ⟨ks1, r2⟩, hrec, rfl, rfl⟩ := h
    dsimp only at hrec ⊢
    obtain ⟨_, hr⟩ := takeN_eq_some htake
    obtain ⟨hlen, hr1⟩ := readKeys_eq_some hrec
    refine ⟨by simp [hlen], ?_⟩
    rw [hr, hr1, List.flatten_cons, List.append_assoc]

private def encIx (ix : CIx) : Bytes :=
  [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++
    encCompact ix.data.length ++ ix.data

private theorem map_ofNat_toNat (as : Bytes) : (as.map UInt8.toNat).map UInt8.ofNat = as := by
  induction as with
  | nil => rfl
  | cons b t ih => simp [ih]

private theorem readIx_eq_some {r r' : Bytes} {ix : CIx}
    (h : readIx r = some (ix, r')) : r = encIx ix ++ r' := by
  simp only [readIx, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨p, r1⟩, hp, ⟨na, r2⟩, hna, ⟨as, r3⟩, has, ⟨nd, r4⟩, hnd, ⟨d, r5⟩, hd, rfl, rfl⟩ := h
  dsimp only at hna has hnd hd ⊢
  have hr := readLE1_eq_some hp
  have hr1 := decCompact_eq_some hna
  obtain ⟨hlen_as, hr2⟩ := takeN_eq_some has
  have hr3 := decCompact_eq_some hnd
  obtain ⟨hlen_d, hr4⟩ := takeN_eq_some hd
  simp only [encIx, List.length_map, hlen_as, hlen_d, map_ofNat_toNat]
  rw [hr, hr1, hr2, hr3, hr4]
  simp only [List.append_assoc]

private theorem readIxs_eq_some : ∀ {n : Nat} {r r' : Bytes} {ixs : List CIx},
    readIxs n r = some (ixs, r') → ixs.length = n ∧ r = (ixs.map encIx).flatten ++ r'
  | 0, r, r', ixs, h => by
    simp only [readIxs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | n + 1, r, r', ixs, h => by
    simp only [readIxs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨ix, r1⟩, hix, ⟨ixs1, r2⟩, hrec, rfl, rfl⟩ := h
    dsimp only at hrec ⊢
    have hr := readIx_eq_some hix
    obtain ⟨hlen, hr1⟩ := readIxs_eq_some hrec
    refine ⟨by simp [hlen], ?_⟩
    rw [hr, hr1, List.map_cons, List.flatten_cons, List.append_assoc]

private def encBody (hdr : Header) (ks : List Pubkey) (bh : Bytes) (ixs : List CIx) : Bytes :=
  [UInt8.ofNat hdr.numSig, UInt8.ofNat hdr.numROSigned, UInt8.ofNat hdr.numROUnsigned] ++
    encCompact ks.length ++ ks.flatten ++ bh ++ encCompact ixs.length ++ (ixs.map encIx).flatten

private theorem decodeBody_eq_some {r r' : Bytes} {hdr : Header} {ks : List Pubkey}
    {bh : Bytes} {ixs : List CIx}
    (h : decodeBody r = some (hdr, ks, bh, ixs, r')) :
    r = encBody hdr ks bh ixs ++ r' := by
  simp only [decodeBody, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨s, r1⟩, hs, ⟨ros, r2⟩, hros, ⟨rou, r3⟩, hrou, ⟨nk, r4⟩, hnk,
    ⟨keys, r5⟩, hkeys, ⟨bh', r6⟩, hbh, ⟨ni, r7⟩, hni, ⟨ixs', r8⟩, hixs,
    rfl, rfl, rfl, rfl, rfl⟩ := h
  dsimp only at hros hrou hnk hkeys hbh hni hixs ⊢
  have hr := readLE1_eq_some hs
  have hr1 := readLE1_eq_some hros
  have hr2 := readLE1_eq_some hrou
  have hr3 := decCompact_eq_some hnk
  obtain ⟨hlen_k, hr4⟩ := readKeys_eq_some hkeys
  obtain ⟨_, hr5⟩ := takeN_eq_some hbh
  have hr6 := decCompact_eq_some hni
  obtain ⟨hlen_i, hr7⟩ := readIxs_eq_some hixs
  simp only [encBody, hlen_k, hlen_i]
  rw [hr, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

private theorem lookupsTail_eq_ok {r : Bytes} (h : lookupsTail r = .ok ()) : r = [0] := by
  unfold lookupsTail at h
  cases hdec : decCompact r with
  | none => simp [hdec] at h
  | some p =>
    obtain ⟨n, rest⟩ := p
    cases n with
    | succ _ => simp [hdec] at h
    | zero =>
      cases rest with
      | cons _ _ => simp [hdec] at h
      | nil =>
        have hr := decCompact_eq_some hdec
        simpa [encCompact] using hr

private def encMessage (m : Msg) : Bytes :=
  if m.versioned then
    0x80 :: (encBody m.header m.keys m.blockhash m.ixs ++ [0])
  else
    encBody m.header m.keys m.blockhash m.ixs

private theorem need_eq_ok {α : Type} {o : Option α} {r : Reason} {a : α}
    (h : need o r = .ok a) : o = some a := by
  cases o <;> simp [need] at h ⊢
  exact h

private theorem decodeMessage_eq_ok {b : Bytes} {m : Msg}
    (h : decodeMessage b = .ok m) : b = encMessage m := by
  unfold decodeMessage at h
  cases b with
  | nil => simp [Bind.bind, Except.bind] at h
  | cons b0 rest =>
    by_cases hlt : b0 < 0x80
    · simp only [hlt, ite_true, Pure.pure, Except.pure, Bind.bind, Except.bind,
        Bool.false_eq_true, ite_false] at h
      cases hbody : need (decodeBody (b0 :: rest)) with
      | error e => simp [hbody] at h
      | ok res =>
        obtain ⟨hdr, ks, bh, ixs, r2⟩ := res
        simp only [hbody] at h
        by_cases hr2 : r2 ≠ []
        · simp [hr2] at h
        · simp only [hr2, ite_false, Except.ok.injEq] at h
          subst h
          have hr2e : r2 = [] := Classical.byContradiction hr2
          have hdb := decodeBody_eq_some (need_eq_ok hbody)
          simp only [encMessage, Bool.false_eq_true, ite_false]
          simpa [hr2e] using hdb
    · by_cases heq : b0 = 0x80
      · subst heq
        simp only [hlt, ite_false, ite_true, Pure.pure, Except.pure, Bind.bind, Except.bind] at h
        cases hbody : need (decodeBody rest) with
        | error e => simp [hbody] at h
        | ok res =>
          obtain ⟨hdr, ks, bh, ixs, r2⟩ := res
          simp only [hbody] at h
          cases htail : lookupsTail r2 with
          | error e => simp [htail] at h
          | ok u =>
            simp only [htail, Except.ok.injEq] at h
            subst h
            have hdb := decodeBody_eq_some (need_eq_ok hbody)
            have ht := lookupsTail_eq_ok htail
            simp only [encMessage, ite_true, hdb, ht]
      · simp [hlt, heq, Bind.bind, Except.bind] at h

private theorem decodeTx_decompose {b : Bytes} {m : Msg}
    (h : decodeTx b = .ok m) :
    ∃ sigs : Bytes, sigs.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ encMessage m := by
  unfold decodeTx at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hns : need (decCompact b) with
  | error e => simp [hns] at h
  | ok p1 =>
    obtain ⟨ns, r1⟩ := p1
    simp only [hns] at h
    cases hsig : need (takeN (64 * ns) r1) with
    | error e => simp [hsig] at h
    | ok p2 =>
      obtain ⟨sigs, r2⟩ := p2
      simp only [hsig] at h
      cases hmsg : decodeMessage r2 with
      | error e => simp [hmsg] at h
      | ok m' =>
        simp only [hmsg] at h
        by_cases hne : ns ≠ m'.header.numSig
        · simp [hne] at h
        · simp only [hne, ite_false, Except.ok.injEq] at h
          subst h
          have hns_eq : ns = m'.header.numSig := Classical.byContradiction hne
          subst hns_eq
          have hb := decCompact_eq_some (need_eq_ok hns)
          obtain ⟨hlen, hr1⟩ := takeN_eq_some (need_eq_ok hsig)
          have hr2 := decodeMessage_eq_ok hmsg
          refine ⟨sigs, hlen, ?_⟩
          rw [hb, hr1, hr2, List.append_assoc]

end LeanGuard

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, hlen, hb⟩ := decodeTx_decompose h
  obtain ⟨sigs', hlen', hb'⟩ := decodeTx_decompose h'
  exact ⟨sigs, sigs', encMessage m, hlen, hlen', hb, hb'⟩
