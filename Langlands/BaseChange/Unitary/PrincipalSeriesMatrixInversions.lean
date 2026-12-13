import Langlands.BaseChange.Unitary.PrincipalSeriesRootTransport

/-! # Inversions and transport of rank-one kinds in a matrix chart

See `PrincipalSeriesMatrixInversions.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel.MatrixChart

open PrincipalSeries

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n}
  {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  (M : C.MatrixChart B) {T : TorusCoordinates B} {R : RootData T}
  {P : Option (StandardLeviShape C.unitary)}

/-- The Weyl action on a pair of matrix positions in one component. -/
def weylEntry (x : B.W) (e : C.MatrixEntry) : C.MatrixEntry :=
  (e.1, M.model.weylPerm x e.1 e.2.1, M.model.weylPerm x e.1 e.2.2)

theorem weylPerm_inv (x : B.W) (w : C.unitary.W) :
    M.model.weylPerm x⁻¹ w = (M.model.weylPerm x w)⁻¹ := by
  rw [← M.model.weylPermHom_apply, map_inv, Pi.inv_apply, M.model.weylPermHom_apply]

@[simp] theorem weylEntry_inv_weylEntry (x : B.W) (e : C.MatrixEntry) :
    M.weylEntry x⁻¹ (M.weylEntry x e) = e := by
  simp [weylEntry, M.weylPerm_inv]

theorem isLongEntry_weylEntry (x : B.W) (e : C.MatrixEntry) :
    C.IsLongEntry (M.weylEntry x e) ↔ C.IsLongEntry e := by
  change C.indexConj (M.weylIndexPerm x (e.1, e.2.1)) = M.weylIndexPerm x (e.1, e.2.2) ↔ _
  rw [← M.weylIndexPerm_indexConj, Equiv.apply_eq_iff_eq]
  rfl

theorem entryWeightHom_weylEntry (R : RootData T) (x : B.W) (e : C.MatrixEntry) (τ : T.Lattice) :
    M.entryWeightHom T (M.weylEntry x e) τ =
      M.entryWeightHom T e (R.action x⁻¹ (Multiplicative.ofAdd τ)).toAdd := by
  have h (i : Fin n) := M.latticeOrd_latticeAction T x⁻¹ τ e.1 (M.model.weylPerm x e.1 i)
  simp [M.weylPerm_inv] at h
  rw [M.action_eq_latticeAction R]
  exact congrArg₂ (· - ·) (h e.2.1).symm (h e.2.2).symm

private theorem weight_sign {τ : T.Lattice}
    (hτ : ∀ w i, M.latticeOrd T w i τ = (i.rev : ℤ) - i) (e : C.MatrixEntry) :
    (0 < M.entryWeightHom T e τ ↔ e.2.1 < e.2.2) ∧
      (M.entryWeightHom T e τ < 0 ↔ e.2.2 < e.2.1) := by
  rw [entryWeightHom, AddMonoidHom.sub_apply, hτ, hτ]
  have := Fin.val_rev e.2.1
  have := Fin.val_rev e.2.2
  omega

theorem exists_regularPositive (hR : C.HasMatrixRootData T R M.incl P) :
    ∃ t, R.IsRegularPositive t := by
  obtain ⟨t, ht⟩ := M.exists_height T
  refine ⟨t, fun i => ?_⟩
  obtain ⟨e, he, hi⟩ := M.exists_rootEntry R hR i
  rw [hi, (M.weight_sign ht e).1]
  exact he.1.1

/-- Detect an inversion in any representative entry of the positive root. -/
theorem mem_inversions_iff (hR : C.HasMatrixRootData T R M.incl P)
    {i : Fin R.count} {e : C.MatrixEntry} (hi : R.root i = M.entryWeightHom T e) (x : B.W) :
    i ∈ R.inversions x ↔ M.model.weylPerm x e.1 e.2.2 < M.model.weylPerm x e.1 e.2.1 := by
  obtain ⟨t, ht⟩ := M.exists_height T
  have hp : R.IsRegularPositive t := by
    intro k
    obtain ⟨f, hf, hk⟩ := M.exists_rootEntry R hR k
    rw [hk, (M.weight_sign ht f).1]
    exact hf.1.1
  rw [hp.mem_inversions_iff, hi, ← M.entryWeightHom_weylEntry R, (M.weight_sign ht _).2]
  rfl

/-- It suffices to check order preservation outside an entry and its mirror. -/
theorem inversions_eq_singleton (hR : C.HasMatrixRootData T R M.incl P)
    {j : Fin R.count} {e : C.MatrixEntry} (hj : R.root j = M.entryWeightHom T e) (s : B.W)
    (hs : M.model.weylPerm s e.1 e.2.2 < M.model.weylPerm s e.1 e.2.1)
    (ho : ∀ f, C.IsRootEntry P f → M.model.weylPerm s f.1 f.2.2 < M.model.weylPerm s f.1 f.2.1 →
      f = e ∨ f = C.mirrorEntry e) : R.inversions s = {j} := by
  ext k
  rw [Finset.mem_singleton]
  constructor
  · intro hk
    obtain ⟨f, hf, he⟩ := M.exists_rootEntry R hR k
    apply R.root_injective
    rw [he, hj]
    rcases ho f hf ((M.mem_inversions_iff hR he s).mp hk) with rfl | rfl
    · rfl
    · exact M.entryWeightHom_mirrorEntry T _
  · rintro rfl
    exact (M.mem_inversions_iff hR hj s).mpr hs

/-- Block preservation for all elements of the chart's Weyl group. -/
def PreservesBlocks (P : Option (StandardLeviShape C.unitary)) : Prop :=
  ∀ x : B.W, ∀ Q ∈ P, ∀ w i, (Q.blocks w).coordinateBlock (M.model.weylPerm x w i) =
    (Q.blocks w).coordinateBlock i

private theorem half_transport (hb : M.PreservesBlocks P) (R : RootData T) (x : B.W)
    {e : C.MatrixEntry} (hp : C.IsPositiveEntry P (M.weylEntry x e))
    (hh : M.HasHalfEntry T P e) : M.HasHalfEntry T P (M.weylEntry x e) := by
  obtain ⟨f, hf, h⟩ := hh
  have he (τ : T.Lattice) : M.entryWeightHom T (M.weylEntry x e) τ =
      2 * M.entryWeightHom T (M.weylEntry x f) τ := by
    rw [M.entryWeightHom_weylEntry R, M.entryWeightHom_weylEntry R, h]
  refine ⟨M.weylEntry x f, ⟨?_, ?_⟩, he⟩
  · obtain ⟨τ, hτ⟩ := M.exists_height T
    have hpos := (M.weight_sign hτ _).1.mpr hp.1
    rw [he] at hpos
    apply (M.weight_sign hτ _).1.mp
    omega
  · intro Q hQ
    simp only [weylEntry, hb x Q hQ]
    exact hf.2 Q hQ

theorem entryKind_weylEntry (hb : M.PreservesBlocks P) (R : RootData T) (D : C.EntryDegrees T.q)
    (x : B.W) {e : C.MatrixEntry} (he : C.IsPositiveEntry P e)
    (hp : C.IsPositiveEntry P (M.weylEntry x e)) :
    entryKind D M T P (M.weylEntry x e) = entryKind D M T P e := by
  have hh : M.HasHalfEntry T P (M.weylEntry x e) ↔ M.HasHalfEntry T P e := by
    refine ⟨fun h => ?_, M.half_transport hb R x hp⟩
    simpa only [weylEntry_inv_weylEntry] using
      M.half_transport hb R x⁻¹ (by rwa [weylEntry_inv_weylEntry]) h
  unfold entryKind
  by_cases hl : C.IsLongEntry e
  · rw [ite_eq_left ((M.isLongEntry_weylEntry x e).mpr hl), ite_eq_left hl]
    by_cases ha : M.HasHalfEntry T P e
    · rw [ite_eq_left (hh.mpr ha), ite_eq_left ha]; rfl
    · rw [ite_eq_right (mt hh.mp ha), ite_eq_right ha]; rfl
  · rw [ite_eq_right (mt (M.isLongEntry_weylEntry x e).mp hl), ite_eq_right hl]; rfl

/-- Rank-one kinds agree along any positive-to-positive Weyl transport. -/
theorem kind_eq_of_mapsRoot (hR : C.HasMatrixRootData T R M.incl P) (hb : M.PreservesBlocks P)
    (D : C.EntryDegrees T.q) {x : B.W} {i j : Fin R.count} (h : R.MapsRoot x i j) :
    R.kind i = R.kind j := by
  obtain ⟨e, he, hi⟩ := M.exists_rootEntry R hR i
  have hj : R.root j = M.entryWeightHom T (M.weylEntry x e) := by
    apply AddMonoidHom.ext
    intro τ
    rw [M.entryWeightHom_weylEntry R, ← hi, h]
  have hp : C.IsPositiveEntry P (M.weylEntry x e) := by
    constructor
    · obtain ⟨τ, hτ⟩ := M.exists_height T
      obtain ⟨f, hf, hj'⟩ := M.exists_rootEntry R hR j
      rw [← (M.weight_sign hτ _).1, ← hj, hj', (M.weight_sign hτ _).1]
      exact hf.1.1
    · intro Q hQ
      simp only [weylEntry, hb x Q hQ]
      exact he.1.2 Q hQ
  rw [M.kind_eq_entryKind R hR D he.1 hi, M.kind_eq_entryKind R hR D hp hj,
    M.entryKind_weylEntry hb R D x he.1 hp]

/-- If the inverse permutation preserves the order of the endpoints, the corresponding
positive root has a positive preimage, with the same rank-one kind. -/
theorem exists_mapsRoot (hR : C.HasMatrixRootData T R M.incl P) (hb : M.PreservesBlocks P)
    (D : C.EntryDegrees T.q) (x : B.W) {j : Fin R.count} {e : C.MatrixEntry}
    (hj : R.root j = M.entryWeightHom T e)
    (hx : M.model.weylPerm x⁻¹ e.1 e.2.1 < M.model.weylPerm x⁻¹ e.1 e.2.2) :
    ∃ i, R.MapsRoot x i j ∧ R.kind i = R.kind j := by
  obtain ⟨t, ht⟩ := M.exists_regularPositive hR
  have hn : j ∉ R.inversions x⁻¹ := mt (M.mem_inversions_iff hR hj _).mp hx.not_gt
  obtain ⟨i, hi | hi⟩ := R.root_action x⁻¹⁻¹ j
  · have hm : R.MapsRoot x⁻¹ j i := hi
    have h : R.MapsRoot x i j := inv_inv x ▸ hm.symm
    exact ⟨i, h, M.kind_eq_of_mapsRoot hR hb D h⟩
  · have hp := (ht.root_pos_iff x⁻¹ j).mpr hn
    rw [hi] at hp
    exact ((ht i).not_gt (neg_pos.mp hp)).elim

end Langlands.BaseChange.Unitary.SimilitudeModel.MatrixChart
