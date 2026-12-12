import Langlands.BaseChange.Unitary.PrincipalSeriesTorusCoordinates
import Mathlib.Algebra.Order.Group.Multiset

/-! # Entry weights of the diagonal similitude torus

See `PrincipalSeriesEntryWeights.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- An entry with its coefficient-field component and two matrix positions. -/
abbrev MatrixEntry := C.unitary.W × Fin n × Fin n

/-- The antidiagonal conjugate of a matrix entry. -/
def mirrorEntry (e : C.MatrixEntry) : C.MatrixEntry :=
  (C.unitary.bar e.1, e.2.2.rev, e.2.1.rev)

@[simp]
theorem mirrorEntry_mirrorEntry (e : C.MatrixEntry) : C.mirrorEntry (C.mirrorEntry e) = e :=
  Prod.ext (C.unitary.bar_involutive e.1) (Prod.ext (Fin.rev_rev _) (Fin.rev_rev _))

/-- Positivity and the standard Levi block condition are invariant under antidiagonal conjugation. -/
theorem isPositiveEntry_mirrorEntry_iff (P : Option (StandardLeviShape C.unitary))
    (e : C.MatrixEntry) : C.IsPositiveEntry P (C.mirrorEntry e) ↔ C.IsPositiveEntry P e := by
  refine and_congr Fin.rev_lt_rev ?_
  constructor <;> intro h Q hQ
  · have hh := h Q hQ
    change (Q.blocks (C.unitary.bar e.1)).coordinateBlock e.2.2.rev =
      (Q.blocks (C.unitary.bar e.1)).coordinateBlock e.2.1.rev at hh
    rw [Q.reverseBlocks, GeneralLinear.BlockShape.coordinateBlock_reverse_rev_eq_iff] at hh
    exact hh.symm
  · change (Q.blocks (C.unitary.bar e.1)).coordinateBlock e.2.2.rev =
      (Q.blocks (C.unitary.bar e.1)).coordinateBlock e.2.1.rev
    rw [Q.reverseBlocks, GeneralLinear.BlockShape.coordinateBlock_reverse_rev_eq_iff]
    exact (h Q hQ).symm

/-- The image of an entry on reversing its orientation. -/
def reverseEntry (e : C.MatrixEntry) : C.MatrixEntry := (e.1, e.2.2, e.2.1)

/-- An entry touching the central position of a conjugation-fixed component. -/
def IsMiddleEntry (e : C.MatrixEntry) : Prop :=
  C.indexConj (e.1, e.2.1) = (e.1, e.2.1) ∨ C.indexConj (e.1, e.2.2) = (e.1, e.2.2)

/-- An entry joining a position to its antidiagonal conjugate in the same component. -/
def IsLongEntry (e : C.MatrixEntry) : Prop := C.indexConj (e.1, e.2.1) = (e.1, e.2.2)

private theorem indexConj_fixed_unique (w : C.unitary.W) (i j : Fin n)
    (hi : C.indexConj (w, i) = (w, i)) (hj : C.indexConj (w, j) = (w, j)) : i = j := by
  have hi' : i.rev = i := congrArg Prod.snd hi
  have hj' : j.rev = j := congrArg Prod.snd hj
  apply Fin.ext
  have h₁ := Fin.val_rev i
  have h₂ := Fin.val_rev j
  rw [hi'] at h₁
  rw [hj'] at h₂
  omega

/-- The sum of the orders at conjugate positions is independent of the diagonal index. -/
theorem diagonalOrd_add_mirror (t : C.T) (w : C.unitary.W) (i j : Fin n) :
    C.diagonalOrd t w i + C.diagonalOrd t (C.unitary.bar w) i.rev =
      C.diagonalOrd t w j + C.diagonalOrd t (C.unitary.bar w) j.rev := by
  let μ := (C.multiplier (t : C.G))⁻¹
  have hμ : C.scalar (μ : S) w ≠ 0 :=
    ((μ.isUnit.map C.scalar).map (Pi.evalMonoidHom (fun v => C.unitary.B v) w)).ne_zero
  have h (a : Fin n) :
      -C.diagonalOrd t (C.unitary.bar w) a.rev =
        (C.unitary.localData w).ord (C.scalar (μ : S) w) + C.diagonalOrd t w a := by
    have he := congrArg (fun y : ∀ v, Langlands.GeneralLinear n (C.unitary.B v) =>
      (y w).val a a) (C.twistPi_toPi (t : C.G))
    change (C.twistPi (C.toPi t) w).val a a = _ at he
    rw [C.twistPi_entry, C.scalarUnits_mul_entry] at he
    have hinv : ((C.toPi (t : C.G) (C.unitary.bar w))⁻¹).val a.rev a.rev =
        (C.toPi (t⁻¹ : C.T) (C.unitary.bar w)).val a.rev a.rev := by
      rw [Subgroup.coe_inv, map_inv, Pi.inv_apply]
    rw [hinv] at he
    have hh := congrArg (C.unitary.localData w).ord he
    rw [C.ord_c, LocalFieldData.ord_mul _ hμ (C.toPi_diag_ne_zero t w a),
      ← C.diagonalOrd_eq_ord, ← C.diagonalOrd_eq_ord, C.diagonalOrd_inv_apply] at hh
    exact hh
  have hi := h i
  have hj := h j
  omega

namespace MatrixChart

variable [IsTopologicalRing S] [T2Space S] [NeZero n]
variable {C} {G : Type*} [Group G] [TopologicalSpace G] {B : PrincipalSeries.BorelData G}
  (M : C.MatrixChart B) (T : PrincipalSeries.TorusCoordinates B)

/-- The difference of the two diagonal order homomorphisms at the ends of an entry. -/
def entryWeightHom (e : C.MatrixEntry) : T.Lattice →+ ℤ :=
  M.latticeOrd T e.1 e.2.1 - M.latticeOrd T e.1 e.2.2

@[simp]
theorem entryWeightHom_apply (e : C.MatrixEntry) (τ : T.Lattice) :
    M.entryWeightHom T e τ = C.entryWeight T M.incl e τ := rfl

@[simp]
theorem entryWeightHom_mirrorEntry (e : C.MatrixEntry) :
    M.entryWeightHom T (C.mirrorEntry e) = M.entryWeightHom T e := by
  apply AddMonoidHom.ext
  intro τ
  have h := C.diagonalOrd_add_mirror (M.incl (T.atUniformizer τ)) e.1 e.2.1 e.2.2
  change C.diagonalOrd (M.incl (T.atUniformizer τ)) (C.unitary.bar e.1) e.2.2.rev -
      C.diagonalOrd (M.incl (T.atUniformizer τ)) (C.unitary.bar e.1) e.2.1.rev =
    C.diagonalOrd (M.incl (T.atUniformizer τ)) e.1 e.2.1 -
      C.diagonalOrd (M.incl (T.atUniformizer τ)) e.1 e.2.2
  omega

@[simp]
theorem entryWeightHom_reverseEntry (e : C.MatrixEntry) :
    M.entryWeightHom T (C.reverseEntry e) = -M.entryWeightHom T e := by
  rw [entryWeightHom, entryWeightHom, neg_sub]
  rfl

end MatrixChart

open Classical in
private def activePosition (z : C.unitary.W × Fin n) : Multiset (C.unitary.W × Fin n) :=
  if C.indexConj z = z then 0 else {z}

/-- The positive part of the orders tested against the elementary cocharacters. -/
def entryPositivePart (e : C.MatrixEntry) : Multiset (C.unitary.W × Fin n) :=
  C.activePosition (e.1, e.2.1) + C.activePosition (C.indexConj (e.1, e.2.2))

open Classical in
private theorem mem_activePosition (a z : C.unitary.W × Fin n) :
    z ∈ C.activePosition a ↔ z = a ∧ C.indexConj a ≠ a := by
  by_cases h : C.indexConj a = a <;> simp [activePosition, h]

theorem mem_entryPositivePart (e : C.MatrixEntry) (z : C.unitary.W × Fin n) :
    z ∈ C.entryPositivePart e ↔
      (z = (e.1, e.2.1) ∧ C.indexConj (e.1, e.2.1) ≠ (e.1, e.2.1)) ∨
      (z = C.indexConj (e.1, e.2.2) ∧ C.indexConj (e.1, e.2.2) ≠ (e.1, e.2.2)) := by
  rw [entryPositivePart, Multiset.mem_add, C.mem_activePosition, C.mem_activePosition,
    C.indexConj_indexConj, ne_comm (a := (e.1, e.2.2))]

private theorem not_mem_entryPositivePart_conj (e : C.MatrixEntry) (he : e.2.1 ≠ e.2.2)
    {z : C.unitary.W × Fin n} (hz : z ∈ C.entryPositivePart e) :
    C.indexConj z ∉ C.entryPositivePart e := by
  intro h
  rw [C.mem_entryPositivePart] at hz h
  have hne : (e.1, e.2.1) ≠ (e.1, e.2.2) := fun heq => he (congrArg Prod.snd heq)
  rcases hz with ⟨rfl, hf⟩ | ⟨rfl, hf⟩
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact hf h
    · exact hne (C.indexConj_injective h)
  · rw [C.indexConj_indexConj] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact hne h.symm
    · exact hf h.symm

open Classical in
theorem card_entryPositivePart (e : C.MatrixEntry) (he : e.2.1 ≠ e.2.2) :
    (C.entryPositivePart e).card = if C.IsMiddleEntry e then 1 else 2 := by
  have hnf : ¬ (C.indexConj (e.1, e.2.1) = (e.1, e.2.1) ∧
      C.indexConj (e.1, e.2.2) = (e.1, e.2.2)) := by
    rintro ⟨hi, hj⟩
    exact he (C.indexConj_fixed_unique _ _ _ hi hj)
  have heq : C.indexConj (C.indexConj (e.1, e.2.2)) = C.indexConj (e.1, e.2.2) ↔
      C.indexConj (e.1, e.2.2) = (e.1, e.2.2) := by
    rw [C.indexConj_indexConj, eq_comm]
  by_cases hi : C.indexConj (e.1, e.2.1) = (e.1, e.2.1)
  · have hj : C.indexConj (e.1, e.2.2) ≠ (e.1, e.2.2) := fun h => hnf ⟨hi, h⟩
    simp [entryPositivePart, activePosition, IsMiddleEntry, heq, hi, hj]
  · by_cases hj : C.indexConj (e.1, e.2.2) = (e.1, e.2.2)
    · simp [entryPositivePart, activePosition, IsMiddleEntry, hi, hj]
    · simp [entryPositivePart, activePosition, IsMiddleEntry, heq, hi, hj]

@[simp]
theorem entryPositivePart_mirrorEntry (e : C.MatrixEntry) :
    C.entryPositivePart (C.mirrorEntry e) = C.entryPositivePart e := by
  change C.activePosition (C.indexConj (e.1, e.2.2)) +
    C.activePosition (C.indexConj (C.indexConj (e.1, e.2.1))) = _
  rw [C.indexConj_indexConj, add_comm, entryPositivePart]

private theorem indexConj_conj_ne_iff (z : C.unitary.W × Fin n) :
    C.indexConj (C.indexConj z) ≠ C.indexConj z ↔ C.indexConj z ≠ z := by
  rw [C.indexConj_indexConj, ne_comm]

open Classical in
private theorem activePosition_eq_iff (a b : C.unitary.W × Fin n) :
    C.activePosition a = C.activePosition b ↔
      a = b ∨ (C.indexConj a = a ∧ C.indexConj b = b) := by
  by_cases ha : C.indexConj a = a
  · by_cases hb : C.indexConj b = b
    · simp [activePosition, ha, hb]
    · have hne : a ≠ b := fun h => hb (h ▸ ha)
      simp [activePosition, ha, hb, hne]
  · by_cases hb : C.indexConj b = b
    · have hne : a ≠ b := fun h => ha (h.symm ▸ hb)
      simp [activePosition, ha, hb, hne]
    · simp [activePosition, ha, hb]

private theorem matrixEntry_ext {e f : C.MatrixEntry} (hl : (e.1, e.2.1) = (f.1, f.2.1))
    (hr : (e.1, e.2.2) = (f.1, f.2.2)) : e = f :=
  Prod.ext (congrArg (fun z : C.unitary.W × Fin n => z.1) hl)
    (Prod.ext (congrArg (fun z : C.unitary.W × Fin n => z.2) hl)
      (congrArg (fun z : C.unitary.W × Fin n => z.2) hr))

private theorem entry_eq_of_left_eq_of_positivePart_eq {e f : C.MatrixEntry}
    (hl : (e.1, e.2.1) = (f.1, f.2.1)) (h : C.entryPositivePart e = C.entryPositivePart f) :
    e = f := by
  apply C.matrixEntry_ext hl
  rw [entryPositivePart, entryPositivePart, hl] at h
  rcases (C.activePosition_eq_iff _ _).mp (add_left_cancel h) with h' | ⟨he, hf⟩
  · exact C.indexConj_injective h'
  · rw [C.indexConj_indexConj] at he hf
    have hw : e.1 = f.1 := congrArg (fun z : C.unitary.W × Fin n => z.1) hl
    have h₁ : C.indexConj (e.1, f.2.2) = (e.1, f.2.2) := by rw [hw, ← hf]
    exact Prod.ext hw (C.indexConj_fixed_unique _ _ _ he.symm h₁)

private theorem entry_eq_or_eq_mirror_of_positivePart_eq_left {e f : C.MatrixEntry}
    (ha : C.indexConj (e.1, e.2.1) ≠ (e.1, e.2.1))
    (h : C.entryPositivePart e = C.entryPositivePart f) : e = f ∨ e = C.mirrorEntry f := by
  have hm : (e.1, e.2.1) ∈ C.entryPositivePart e :=
    (C.mem_entryPositivePart _ _).mpr (Or.inl ⟨rfl, ha⟩)
  rw [h, C.mem_entryPositivePart] at hm
  rcases hm with ⟨hl, -⟩ | ⟨hl, -⟩
  · exact Or.inl (C.entry_eq_of_left_eq_of_positivePart_eq hl h)
  · exact Or.inr (C.entry_eq_of_left_eq_of_positivePart_eq hl
      ((C.entryPositivePart_mirrorEntry f).symm ▸ h))

/-- Entries with the same positive multiset are equal up to antidiagonal conjugation. -/
theorem entry_eq_or_eq_mirror_of_positivePart_eq {e f : C.MatrixEntry} (he : e.2.1 ≠ e.2.2)
    (h : C.entryPositivePart e = C.entryPositivePart f) : e = f ∨ e = C.mirrorEntry f := by
  by_cases ha : C.indexConj (e.1, e.2.1) = (e.1, e.2.1)
  · have hb : C.indexConj (e.1, e.2.2) ≠ (e.1, e.2.2) :=
      fun hb => he (C.indexConj_fixed_unique _ _ _ ha hb)
    have hb' := (C.indexConj_conj_ne_iff (e.1, e.2.2)).2 hb
    rcases C.entry_eq_or_eq_mirror_of_positivePart_eq_left (e := C.mirrorEntry e) hb'
        ((C.entryPositivePart_mirrorEntry e).trans h) with heq | heq
    · exact Or.inr (by rw [← heq, C.mirrorEntry_mirrorEntry])
    · exact Or.inl ((Function.LeftInverse.injective C.mirrorEntry_mirrorEntry) heq)
  · exact C.entry_eq_or_eq_mirror_of_positivePart_eq_left ha h

open Classical in
private theorem entryPositivePart_of_right_fixed (e : C.MatrixEntry) (he : e.2.1 ≠ e.2.2)
    (hb : C.indexConj (e.1, e.2.2) = (e.1, e.2.2)) :
    C.entryPositivePart e = {(e.1, e.2.1)} := by
  have ha : C.indexConj (e.1, e.2.1) ≠ (e.1, e.2.1) :=
    fun ha => he (C.indexConj_fixed_unique _ _ _ ha hb)
  simp [entryPositivePart, activePosition, ha, hb]

open Classical in
private theorem entryPositivePart_of_not_middle (e : C.MatrixEntry) (he : ¬ C.IsMiddleEntry e) :
    C.entryPositivePart e = {(e.1, e.2.1)} + {C.indexConj (e.1, e.2.2)} := by
  have h := not_or.mp he
  simp [entryPositivePart, activePosition, h.1, (C.indexConj_conj_ne_iff _).2 h.2]

open Classical in
/-- A doubled entry multiset comes from a pair of conjugate endpoints and a fixed middle
position. -/
theorem long_and_middle_of_entryPositivePart_eq_two_nsmul {e f : C.MatrixEntry}
    (he : e.2.1 ≠ e.2.2) (hf : f.2.1 ≠ f.2.2)
    (h : C.entryPositivePart e = 2 • C.entryPositivePart f) :
    C.IsLongEntry e ∧ ∃ c : Fin n, C.indexConj (e.1, c) = (e.1, c) ∧
      (f = (e.1, e.2.1, c) ∨ f = (e.1, c, e.2.2)) := by
  have hc := congrArg Multiset.card h
  rw [Multiset.card_nsmul, C.card_entryPositivePart e he, C.card_entryPositivePart f hf] at hc
  have hnm : ¬ C.IsMiddleEntry e := by split_ifs at hc <;> omega
  have hm : C.IsMiddleEntry f := by split_ifs at hc <;> omega
  obtain ⟨f', hff', hne, hright⟩ :
      ∃ f' : C.MatrixEntry, (f' = f ∨ f' = C.mirrorEntry f) ∧ f'.2.1 ≠ f'.2.2 ∧
        C.indexConj (f'.1, f'.2.2) = (f'.1, f'.2.2) := by
    rcases hm with hl | hr
    · refine ⟨C.mirrorEntry f, Or.inr rfl, fun hh => hf (Fin.rev_inj.mp hh).symm, ?_⟩
      change C.indexConj (C.indexConj (f.1, f.2.1)) = C.indexConj (f.1, f.2.1)
      rw [hl]
      exact hl
    · exact ⟨f, Or.inl rfl, hf, hr⟩
  have hpart : C.entryPositivePart f = {(f'.1, f'.2.1)} := by
    have h' := C.entryPositivePart_of_right_fixed f' hne hright
    rcases hff' with rfl | rfl
    · exact h'
    · rwa [C.entryPositivePart_mirrorEntry] at h'
  rw [C.entryPositivePart_of_not_middle e hnm, hpart, two_nsmul] at h
  have hl : (e.1, e.2.1) = (f'.1, f'.2.1) := by
    have hh : (e.1, e.2.1) ∈
        ({(e.1, e.2.1)} + {C.indexConj (e.1, e.2.2)} : Multiset _) := by simp
    simpa [h] using hh
  have hr : C.indexConj (e.1, e.2.2) = (f'.1, f'.2.1) := by
    have hh : C.indexConj (e.1, e.2.2) ∈
        ({(e.1, e.2.1)} + {C.indexConj (e.1, e.2.2)} : Multiset _) := by simp
    simpa [h] using hh
  have he' : C.indexConj (e.1, e.2.1) = (e.1, e.2.2) :=
    C.indexConj_injective ((C.indexConj_indexConj _).trans (hl.trans hr.symm))
  have hw : e.1 = f'.1 := congrArg (fun z : C.unitary.W × Fin n => z.1) hl
  refine ⟨he', f'.2.2, by rw [hw, hright], ?_⟩
  have hef : f' = (e.1, e.2.1, f'.2.2) :=
    Prod.ext hw.symm (Prod.ext (congrArg (fun z : C.unitary.W × Fin n => z.2) hl).symm rfl)
  rcases hff' with hff | hff
  · exact Or.inl (hff.symm.trans hef)
  · have hfr := congrArg C.mirrorEntry (hff.symm.trans hef)
    rw [C.mirrorEntry_mirrorEntry] at hfr
    have hcr : C.indexConj (e.1, f'.2.2) = (e.1, f'.2.2) := by rw [hw, hright]
    have hrf : C.mirrorEntry (e.1, e.2.1, f'.2.2) = (e.1, f'.2.2, e.2.2) :=
      Prod.ext (congrArg (fun z : C.unitary.W × Fin n => z.1) he')
        (Prod.ext (congrArg (fun z : C.unitary.W × Fin n => z.2) hcr)
          (congrArg (fun z : C.unitary.W × Fin n => z.2) he'))
    exact Or.inr (hfr.trans hrf)

open Classical in
private theorem activePosition_count_sub (a z : C.unitary.W × Fin n) :
    ((C.activePosition a).count z : ℤ) - ((C.activePosition a).count (C.indexConj z) : ℤ) =
      (if a = z then 1 else 0) - (if C.indexConj a = z then 1 else 0) := by
  by_cases h : C.indexConj a = a
  · simp [activePosition, h]
  · have heq : C.indexConj z = a ↔ C.indexConj a = z := by
      rw [← C.indexConj_injective.eq_iff (a := C.indexConj z) (b := a), C.indexConj_indexConj,
        eq_comm]
    simp only [activePosition, h, ↓reduceIte, Multiset.count_singleton, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, heq]
    by_cases hza : z = a
    · rw [hza]
    · simp [hza, Ne.symm hza]

namespace MatrixChart

variable [IsTopologicalRing S] [T2Space S] [NeZero n]
variable {C} {G : Type*} [Group G] [TopologicalSpace G] {B : PrincipalSeries.BorelData G}
  (M : C.MatrixChart B) (T : PrincipalSeries.TorusCoordinates B)

open Classical in
private theorem entryWeightHom_basisVector (e : C.MatrixEntry) (z : C.unitary.W × Fin n) :
    M.entryWeightHom T e (M.basisVector T z) =
      ((C.entryPositivePart e).count z : ℤ) - ((C.entryPositivePart e).count (C.indexConj z) : ℤ) := by
  change M.latticeOrd T e.1 e.2.1 (M.basisVector T z) -
    M.latticeOrd T e.1 e.2.2 (M.basisVector T z) = _
  rw [M.latticeOrd_basisVector, M.latticeOrd_basisVector]
  simp only [entryPositivePart, Multiset.count_add, Nat.cast_add]
  have h1 := C.activePosition_count_sub (e.1, e.2.1) z
  have h2 := C.activePosition_count_sub (C.indexConj (e.1, e.2.2)) z
  rw [C.indexConj_indexConj] at h2
  omega

open Classical in
/-- The nonnegative part of the weight on a position cocharacter recovers the multiplicity
of the position in the positive multiset. -/
theorem toNat_entryWeightHom_basisVector (e : C.MatrixEntry) (he : e.2.1 ≠ e.2.2)
    (z : C.unitary.W × Fin n) :
    (M.entryWeightHom T e (M.basisVector T z)).toNat = (C.entryPositivePart e).count z := by
  rw [M.entryWeightHom_basisVector]
  by_cases h : z ∈ C.entryPositivePart e
  · rw [Multiset.count_eq_zero_of_notMem (C.not_mem_entryPositivePart_conj e he h)]
    omega
  · rw [Multiset.count_eq_zero_of_notMem h]
    omega

open Classical in
/-- A nonnegative multiple of an entry weight gives the same multiple of the corresponding
multiset of positive positions. -/
theorem entryPositivePart_eq_nsmul_of_weight_eq (e e' : C.MatrixEntry)
    (he : e.2.1 ≠ e.2.2) (he' : e'.2.1 ≠ e'.2.2) (k : ℕ)
    (h : ∀ τ, M.entryWeightHom T e τ = (k : ℤ) * M.entryWeightHom T e' τ) :
    C.entryPositivePart e = k • C.entryPositivePart e' := by
  apply Multiset.ext'
  intro z
  rw [← M.toNat_entryWeightHom_basisVector T e he, Multiset.count_nsmul,
    ← M.toNat_entryWeightHom_basisVector T e' he', h]
  let a := M.entryWeightHom T e' (M.basisVector T z)
  change ((k : ℤ) * a).toNat = k * a.toNat
  by_cases ha : 0 ≤ a
  · rw [Int.toNat_mul (Int.natCast_nonneg k) ha, Int.toNat_natCast]
  · have ha' := le_of_lt (lt_of_not_ge ha)
    rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) ha'),
      Int.toNat_of_nonpos ha', mul_zero]

/-- The only equal weights of entries with distinct endpoints are the mirrored entries. -/
theorem entryWeightHom_eq_iff {e f : C.MatrixEntry} (he : e.2.1 ≠ e.2.2) (hf : f.2.1 ≠ f.2.2) :
    M.entryWeightHom T e = M.entryWeightHom T f ↔ e = f ∨ e = C.mirrorEntry f := by
  constructor
  · intro h
    apply C.entry_eq_or_eq_mirror_of_positivePart_eq he
    simpa using M.entryPositivePart_eq_nsmul_of_weight_eq T e f he hf 1 (by simp [h])
  · rintro (rfl | rfl)
    · rfl
    · exact M.entryWeightHom_mirrorEntry T f

/-- If an entry joins conjugate positions and there is a fixed middle position, its weight
is twice the weight from the first position to the middle. -/
theorem entryWeightHom_long_eq_two_mul (w : C.unitary.W) (i j c : Fin n)
    (hl : C.indexConj (w, i) = (w, j)) (hc : C.indexConj (w, c) = (w, c)) (τ : T.Lattice) :
    M.entryWeightHom T (w, i, j) τ = 2 * M.entryWeightHom T (w, i, c) τ := by
  have hh := C.diagonalOrd_add_mirror (M.incl (T.atUniformizer τ)) w i c
  have hw : C.unitary.bar w = w := congrArg Prod.fst hl
  have hji : i.rev = j := congrArg Prod.snd hl
  have hcc : c.rev = c := congrArg Prod.snd hc
  rw [hw, hji, hcc] at hh
  change C.diagonalOrd _ w i - C.diagonalOrd _ w j =
    2 * (C.diagonalOrd _ w i - C.diagonalOrd _ w c)
  omega

/-- Doubling an entry weight can only join conjugate positions through a fixed midpoint. -/
theorem long_and_middle_of_entryWeightHom_eq_two_mul {e f : C.MatrixEntry}
    (he : e.2.1 ≠ e.2.2) (hf : f.2.1 ≠ f.2.2)
    (h : ∀ τ, M.entryWeightHom T e τ = 2 * M.entryWeightHom T f τ) :
    C.IsLongEntry e ∧ ∃ c : Fin n, C.indexConj (e.1, c) = (e.1, c) ∧
      (f = (e.1, e.2.1, c) ∨ f = (e.1, c, e.2.2)) :=
  C.long_and_middle_of_entryPositivePart_eq_two_nsmul he hf
    (M.entryPositivePart_eq_nsmul_of_weight_eq T e f he hf 2 h)

end MatrixChart

end Langlands.BaseChange.Unitary.SimilitudeModel
