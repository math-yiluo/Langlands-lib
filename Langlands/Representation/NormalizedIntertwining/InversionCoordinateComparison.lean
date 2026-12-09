import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry
import Langlands.Representation.CuspidalSupport.MinimalJacquetProof
import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPoint

/-!
# Matrix coordinates of the intertwining integral

The coordinates of the integration radical are precisely the matrix entries
in the inversions of the coordinate permutation on the target side.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- Inversions of the inverse coordinate permutation, ordered as rows and
columns of the integration radical in the target parabolic. -/
abbrev TargetCoordinateInversion (w : Equiv.Perm (Fin N)) :=
  {ab : Fin N × Fin N // ab.1 < ab.2 ∧ w.symm ab.2 < w.symm ab.1}

private theorem inversion_index_iff (i j : Fin B.length)
    (a : Fin ((permutedShape B σ).size i)) (b : Fin ((permutedShape B σ).size j)) :
    ((permutedShape B σ).index i a < (permutedShape B σ).index j b ∧
      (B.blockPermutation σ⁻¹).symm ((permutedShape B σ).index j b) <
        (B.blockPermutation σ⁻¹).symm ((permutedShape B σ).index i a)) ↔
      i < j ∧ σ⁻¹ j < σ⁻¹ i := by
  erw [B.blockPermutation_symm_index σ⁻¹ j b, B.blockPermutation_symm_index σ⁻¹ i a,
    (permutedShape B σ).index_lt_iff a b, B.index_lt_iff b a]
  change ((i < j ∨ i = j ∧ a.val < b.val) ∧
    (σ⁻¹ j < σ⁻¹ i ∨ σ⁻¹ j = σ⁻¹ i ∧ b.val < a.val)) ↔ _
  by_cases h : i = j
  · subst j
    simp only [lt_irrefl, eq_self, true_and, false_or, false_and]
    exact iff_false_intro fun h => h.1.asymm h.2
  · have h' := (σ⁻¹ : Equiv.Perm (Fin B.length)).injective.ne (Ne.symm h)
    simp only [h, h', false_and, or_false]

/-- Passage from rectangular block coordinates to the corresponding matrix
entries is a bijection. -/
def inversionCoordinateEquiv : InversionCoordinates B σ ≃
    TargetCoordinateInversion (B.blockPermutation σ⁻¹) :=
  Equiv.ofBijective
    (fun x => ⟨((permutedShape B σ).index x.1.1.1.1 x.2.1,
        (permutedShape B σ).index x.1.1.1.2 x.2.2),
      (inversion_index_iff B σ _ _ _ _).mpr ⟨x.1.1.2, x.1.2⟩⟩)
    (by
      let C := permutedShape B σ
      constructor
      · rintro ⟨⟨⟨⟨i, j⟩, hij⟩, hji⟩, a, b⟩ ⟨⟨⟨⟨k, l⟩, hkl⟩, hlk⟩, c, d⟩ h
        have h₁ : C.indexEquiv ⟨i, a⟩ = C.indexEquiv ⟨k, c⟩ :=
          congrArg (fun y : TargetCoordinateInversion (B.blockPermutation σ⁻¹) => y.val.1) h
        have h₂ : C.indexEquiv ⟨j, b⟩ = C.indexEquiv ⟨l, d⟩ :=
          congrArg (fun y : TargetCoordinateInversion (B.blockPermutation σ⁻¹) => y.val.2) h
        cases C.indexEquiv.injective h₁
        cases C.indexEquiv.injective h₂
        rfl
      · rintro ⟨⟨a, b⟩, hab⟩
        obtain ⟨⟨i, c⟩, rfl⟩ := C.indexEquiv.surjective a
        obtain ⟨⟨j, d⟩, rfl⟩ := C.indexEquiv.surjective b
        obtain ⟨hij, hji⟩ := (inversion_index_iff B σ i j c d).mp hab
        exact ⟨⟨⟨⟨(i, j), hij⟩, hji⟩, c, d⟩, rfl⟩)

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- Each entry of the integration radical depends only on the coordinate
permutation and the data on its target-side inversions. -/
theorem inversionRadical_apply_coordinate (x : InversionCoordinates B σ → F.Carrier)
    (a b : Fin N) :
    inversionRadical B σ x a b =
      if h : a < b ∧ (B.blockPermutation σ⁻¹).symm b < (B.blockPermutation σ⁻¹).symm a
      then x ((inversionCoordinateEquiv B σ).symm ⟨(a, b), h⟩)
      else if a = b then 1 else 0 := by
  let C := permutedShape B σ
  let X : C.RadicalCoordinates F.Carrier := fun ij a b =>
    if h : σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1 then x ⟨⟨ij, h⟩, (a, b)⟩ else 0
  obtain ⟨⟨i, c⟩, rfl⟩ := C.indexEquiv.surjective a
  obtain ⟨⟨j, d⟩, rfl⟩ := C.indexEquiv.surjective b
  change C.radicalMatrix F.Carrier X (C.index i c) (C.index j d) = _
  have h := inversion_index_iff B σ i j c d
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [C.radicalMatrix_apply_upper F.Carrier X hij c d]
    dsimp only [X]
    have hne := (C.index_lt_index_of_block_lt hij c d).ne
    by_cases hrev : σ⁻¹ j < σ⁻¹ i
    · have h' := h.mpr ⟨hij, hrev⟩
      erw [dite_eq_left h', dite_eq_left hrev]
      congr 1
      apply (inversionCoordinateEquiv B σ).injective
      exact ((inversionCoordinateEquiv B σ).apply_symm_apply _).symm
    · have h' : ¬ (C.index i c < C.index j d ∧
          (B.blockPermutation σ⁻¹).symm (C.index j d) <
            (B.blockPermutation σ⁻¹).symm (C.index i c)) := fun h'' => hrev (h.mp h'').2
      erw [dite_eq_right h', dite_eq_right hrev, ite_eq_right hne]
  · rw [C.radicalMatrix_apply_same F.Carrier X i c d]
    have h' : ¬ (C.index i c < C.index i d ∧
        (B.blockPermutation σ⁻¹).symm (C.index i d) <
          (B.blockPermutation σ⁻¹).symm (C.index i c)) := fun h'' => (lt_irrefl i) (h.mp h'').1
    erw [dite_eq_right h']
    exact if_congr (Geometric.index_strictMono C i).injective.eq_iff.symm rfl rfl
  · rw [C.radicalMatrix_apply_lower F.Carrier X hji c d]
    have hlt := C.index_lt_index_of_block_lt hji d c
    erw [dite_eq_right (fun h => hlt.asymm h.1), ite_eq_right hlt.ne.symm]

variable (C : BlockShape N) (τ : Equiv.Perm (Fin C.length))

/-- Two block permutations inducing the same permutation of matrix coordinates
have the same integration coordinates, indexed by their common matrix entries. -/
def inversionCoordinatesCongr
    (h : B.blockPermutation σ⁻¹ = C.blockPermutation τ⁻¹) :
    InversionCoordinates B σ ≃ InversionCoordinates C τ :=
  (inversionCoordinateEquiv B σ).trans
    ((Equiv.subtypeEquivRight
      (p := fun ab : Fin N × Fin N =>
        ab.1 < ab.2 ∧ (B.blockPermutation σ⁻¹).symm ab.2 < (B.blockPermutation σ⁻¹).symm ab.1)
      (q := fun ab : Fin N × Fin N =>
        ab.1 < ab.2 ∧ (C.blockPermutation τ⁻¹).symm ab.2 < (C.blockPermutation τ⁻¹).symm ab.1)
      fun _ => by rw [h]).trans (inversionCoordinateEquiv C τ).symm)

/-- Equality of coordinate permutations gives equality of the Weyl representatives. -/
theorem weylRepresentative_eq_of_coordinate_eq
    (h : B.blockPermutation σ⁻¹ = C.blockPermutation τ⁻¹) :
    weylRepresentative (F := F) B σ = weylRepresentative (F := F) C τ :=
  congrArg (titsLift F) h

/-- Reindexing the integration coordinates preserves the actual radical element. -/
theorem inversionRadical_eq_of_coordinate_eq
    (h : B.blockPermutation σ⁻¹ = C.blockPermutation τ⁻¹)
    (x : InversionCoordinates B σ → F.Carrier) :
    inversionRadical C τ (x ∘ (inversionCoordinatesCongr B σ C τ h).symm) =
      inversionRadical B σ x := by
  apply Units.ext
  ext a b
  rw [inversionRadical_apply_coordinate, inversionRadical_apply_coordinate]
  by_cases hab : a < b ∧ (B.blockPermutation σ⁻¹).symm b < (B.blockPermutation σ⁻¹).symm a
  · have hab' : a < b ∧ (C.blockPermutation τ⁻¹).symm b < (C.blockPermutation τ⁻¹).symm a :=
      h ▸ hab
    rw [dite_eq_left hab, dite_eq_left hab']
    simp only [Function.comp_apply, inversionCoordinatesCongr, Equiv.symm_trans,
      Equiv.trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rfl
  · have hab' : ¬ (a < b ∧ (C.blockPermutation τ⁻¹).symm b < (C.blockPermutation τ⁻¹).symm a) :=
      h ▸ hab
    rw [dite_eq_right hab, dite_eq_right hab']

open MeasureTheory in
/-- The product measure on radical coordinates is invariant under the reindexing. -/
theorem measurePreserving_inversionCoordinatesCongr {K : Type*} [MeasurableSpace K]
    (μ : Measure K) [SigmaFinite μ]
    (h : B.blockPermutation σ⁻¹ = C.blockPermutation τ⁻¹) :
    MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : InversionCoordinates C τ => K)
        (inversionCoordinatesCongr B σ C τ h))
      (Measure.pi fun _ : InversionCoordinates B σ => μ)
      (Measure.pi fun _ : InversionCoordinates C τ => μ) :=
  measurePreserving_piCongrLeft (fun _ => μ) (inversionCoordinatesCongr B σ C τ h)

/-- The ambient coordinate depends on the ordered shape and the two indices. -/
theorem index_eq_of_shape_eq {D E : BlockShape N} (h : D = E)
    {i : Fin D.length} {j : Fin E.length} {a : Fin (D.size i)} {b : Fin (E.size j)}
    (hij : i.val = j.val) (hab : a.val = b.val) :
    D.index i a = E.index j b := by
  subst E
  obtain rfl : i = j := Fin.ext hij
  obtain rfl : a = b := Fin.ext hab
  rfl

/-- Refining each block into consecutive subblocks leaves the underlying
coordinate permutation of an outer block reordering unchanged. -/
theorem blockPermutation_refinedPermutation (S : Geometric.BlockRefinement B) :
    (B.flatten S).blockPermutation (refinedPermutation B S σ)⁻¹ =
      B.blockPermutation σ⁻¹ := by
  let B' := permutedShape B σ
  let S' : Geometric.BlockRefinement B' := fun i => S (σ⁻¹ i)
  let reindex := (Equiv.sigmaCongrLeft
    (β := fun i : Fin B.length => Fin (S i).length) σ.symm).symm
  let e := (B.flattenBlockEquiv S).symm.trans (reindex.trans (B'.flattenBlockEquiv S'))
  have hl : (B'.flatten S').length = (B.flatten S).length := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  let π := refinedPermutation B S σ
  have hinv (i : Fin B.length) (j : Fin (S (σ⁻¹ i)).length) :
      π⁻¹ (Fin.cast hl (B'.flattenBlockEquiv S' ⟨i, j⟩)) =
        B.flattenBlockEquiv S ⟨σ⁻¹ i, j⟩ := by
    apply (Equiv.symm_apply_eq π).mpr
    change Fin.cast hl (B'.flattenBlockEquiv S' ⟨i, j⟩) =
      Fin.cast hl (B'.flattenBlockEquiv S'
        (reindex ((B.flattenBlockEquiv S).symm (B.flattenBlockEquiv S ⟨σ⁻¹ i, j⟩))))
    rw [Equiv.symm_apply_apply]
    have hreindex : reindex ⟨σ⁻¹ i, j⟩ = ⟨i, j⟩ :=
      (Equiv.symm_apply_eq _).mpr rfl
    rw [hreindex]
    rfl
  have hshape : (B.flatten S).permute π⁻¹ = B'.flatten S' := by
    refine BlockShape.ext_of_size hl.symm ?_
    intro k
    obtain ⟨⟨i, j⟩, rfl⟩ :=
      ((B'.flattenBlockEquiv S').trans (finCongr hl)).surjective k
    change (B.flatten S).size (π⁻¹ (Fin.cast hl (B'.flattenBlockEquiv S' ⟨i, j⟩))) =
      (B'.flatten S').size (Fin.cast hl.symm (Fin.cast hl (B'.flattenBlockEquiv S' ⟨i, j⟩)))
    calc
      _ = (B.flatten S).size (B.flattenBlockEquiv S ⟨σ⁻¹ i, j⟩) :=
        congrArg (B.flatten S).size (hinv i j)
      _ = (S (σ⁻¹ i)).size j := B.flatten_size_flattenBlockEquiv S _
      _ = (B'.flatten S').size (B'.flattenBlockEquiv S' ⟨i, j⟩) :=
        (B'.flatten_size_flattenBlockEquiv S' ⟨i, j⟩).symm
      _ = _ := congrArg (B'.flatten S').size (Fin.ext rfl)
  apply Equiv.ext
  intro x
  obtain ⟨⟨i₀, y⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨i, rfl⟩ := (σ⁻¹ : Equiv.Perm (Fin B.length)).surjective i₀
  obtain ⟨⟨j, a⟩, rfl⟩ := (S' i).indexEquiv.surjective y
  let k := Fin.cast hl (B'.flattenBlockEquiv S' ⟨i, j⟩)
  let c := Fin.cast (B.flatten_size_flattenBlockEquiv S ⟨σ⁻¹ i, j⟩).symm a
  let c' : Fin ((B.flatten S).size (π⁻¹ k)) :=
    Fin.cast (congrArg (B.flatten S).size (hinv i j).symm) c
  have hc : (B.flatten S).index (B.flattenBlockEquiv S ⟨σ⁻¹ i, j⟩) c =
      (B.flatten S).index (π⁻¹ k) c' :=
    index_eq_of_shape_eq rfl (congrArg Fin.val (hinv i j).symm) rfl
  change (B.flatten S).blockPermutation π⁻¹ (B.index (σ⁻¹ i) ((S (σ⁻¹ i)).index j a)) =
    B.blockPermutation σ⁻¹ (B.index (σ⁻¹ i) ((S (σ⁻¹ i)).index j a))
  calc
    _ = (B.flatten S).blockPermutation π⁻¹
        ((B.flatten S).index (B.flattenBlockEquiv S ⟨σ⁻¹ i, j⟩) c) :=
      congrArg ((B.flatten S).blockPermutation π⁻¹) (B.index_index_eq_flatten S ⟨σ⁻¹ i, j⟩ a)
    _ = (B.flatten S).blockPermutation π⁻¹ ((B.flatten S).index (π⁻¹ k) c') :=
      congrArg ((B.flatten S).blockPermutation π⁻¹) hc
    _ = ((B.flatten S).permute π⁻¹).index k c' :=
      (B.flatten S).blockPermutation_index π⁻¹ k c'
    _ = (B'.flatten S').index (B'.flattenBlockEquiv S' ⟨i, j⟩)
        (Fin.cast (B'.flatten_size_flattenBlockEquiv S' ⟨i, j⟩).symm a) :=
      index_eq_of_shape_eq hshape rfl rfl
    _ = B'.index i ((S' i).index j a) := (B'.index_index_eq_flatten S' ⟨i, j⟩ a).symm
    _ = _ := (B.blockPermutation_index σ⁻¹ i _).symm

end Langlands.NormalizedIntertwining
