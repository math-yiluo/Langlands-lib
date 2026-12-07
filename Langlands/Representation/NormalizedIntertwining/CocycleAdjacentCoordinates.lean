import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentWeyl
import Langlands.Representation.NormalizedIntertwining.CocycleIntegral
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonAffineParameters
import Langlands.Representation.RankinSelberg.Measures

/-! # Coordinates of an adjacent intertwining integral -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {N : ℕ}
  (B : BlockShape N) {i j : Fin B.length}

private def adjacentInvertedPair (hij : i.val + 1 = j.val) :
    InvertedPair B (Equiv.swap i j) :=
  have hlt : i < j := by
    change i.val < j.val
    omega
  ⟨⟨(i, j), hlt⟩, by
    change (Equiv.swap i j).symm j < (Equiv.swap i j).symm i
    rwa [Equiv.symm_swap, Equiv.swap_apply_right, Equiv.swap_apply_left]⟩

private theorem eq_adjacentInvertedPair (hij : i.val + 1 = j.val)
    (a : InvertedPair B (Equiv.swap i j)) : a = adjacentInvertedPair B hij := by
  have hmem : a.1.1 ∈ permutationInversions B.length (Equiv.swap i j) := by
    refine (mem_permutationInversions_iff _ _ _).mpr ⟨a.1.2, ?_⟩
    have h := a.property
    change (Equiv.swap i j).symm a.1.1.2 < (Equiv.swap i j).symm a.1.1.1 at h
    rwa [Equiv.symm_swap] at h
  rw [permutationInversions_adjacent B hij] at hmem
  change (a.1.1 : Fin B.length × Fin B.length) ∈ ({(i, j)} :
    Finset (Fin B.length × Fin B.length)) at hmem
  exact Subtype.ext (Subtype.ext (Finset.mem_singleton.mp hmem))

private theorem adjacentRowSize (t : Equiv.Perm (Fin B.length)) (ht : t = Equiv.swap i j) :
    (permutedShape B t).size i = B.size j := by
  subst t
  change B.size ((Equiv.swap i j).symm i) = B.size j
  rw [Equiv.symm_swap, Equiv.swap_apply_left]

private theorem adjacentColumnSize (t : Equiv.Perm (Fin B.length)) (ht : t = Equiv.swap i j) :
    (permutedShape B t).size j = B.size i := by
  subst t
  change B.size ((Equiv.swap i j).symm j) = B.size i
  rw [Equiv.symm_swap, Equiv.swap_apply_right]

/-- In target order the inversion coordinates of an adjacent swap form one
rectangle, with rows from the second source block and columns from the first. -/
def adjacentInversionCoordinates (hij : i.val + 1 = j.val) :
    InversionCoordinates B (Equiv.swap i j) ≃
      Σ _ : Fin (B.size j), Fin (B.size i) := by
  let t := Equiv.swap i j
  let a := adjacentInvertedPair B hij
  letI : Unique (InvertedPair B t) := ⟨⟨a⟩, eq_adjacentInvertedPair B hij⟩
  let e := Equiv.uniqueSigma
    (fun b : InvertedPair B t => Fin ((permutedShape B t).size b.1.1.1) ×
      Fin ((permutedShape B t).size b.1.1.2))
  exact e.trans (((finCongr (adjacentRowSize B t rfl)).prodCongr
    (finCongr (adjacentColumnSize B t rfl))).trans (Equiv.sigmaEquivProd _ _).symm)

/-- Read the inversion coordinates as a matrix with the exchanged ranks in target order. -/
def adjacentRectangle [MeasurableSpace F.Carrier] (hij : i.val + 1 = j.val) :
    (InversionCoordinates B (Equiv.swap i j) → F.Carrier) ≃ᵐ
      Matrix (Fin (B.size j)) (Fin (B.size i)) F.Carrier :=
  (MeasurableEquiv.piCongrLeft (fun _ => F.Carrier) (adjacentInversionCoordinates B hij)).trans
    (MeasurableEquiv.piCurry (fun (_ : Fin (B.size j)) (_ : Fin (B.size i)) => F.Carrier))

/-- Reindex the product integral in inversion coordinates by the entries of the
rectangle, preserving the product of the given field measure. -/
theorem measurePreserving_adjacentRectangle [TopologicalSpace F.Carrier]
    [MeasurableSpace F.Carrier]
    (ν : AdditiveHaarMeasure F.Carrier) [SigmaFinite ν.measure]
    (hij : i.val + 1 = j.val) :
    MeasurePreserving (adjacentRectangle B (F := F) hij)
      (Measure.pi fun _ => ν.measure)
      (rectangularMeasure ν (B.size j) (B.size i)) := by
  let e := adjacentInversionCoordinates B hij
  have h := measurePreserving_piCongrLeft (α := fun _ : Σ _ : Fin (B.size j), Fin (B.size i) =>
    F.Carrier) (fun _ => ν.measure) e
  exact (finitePiCurry_preserving (fun (_ : Fin (B.size j)) (_ : Fin (B.size i)) =>
    ν.measure)).comp h

/-- The point of the adjacent inversion radical with the given rectangular entries. -/
def adjacentRectangleRadical (hij : i.val + 1 = j.val)
    (Y : Matrix (Fin (B.size j)) (Fin (B.size i)) F.Carrier) : GeneralLinear N F.Carrier :=
  inversionRadical B (Equiv.swap i j) fun a =>
    Y (adjacentInversionCoordinates B hij a).1 (adjacentInversionCoordinates B hij a).2

/-- The exchanged upper block of the radical matrix is the supplied rectangle. -/
theorem adjacentRectangleRadical_apply (hij : i.val + 1 = j.val)
    (Y : Matrix (Fin (B.size j)) (Fin (B.size i)) F.Carrier)
    (r : Fin ((permutedShape B (Equiv.swap i j)).size i))
    (s : Fin ((permutedShape B (Equiv.swap i j)).size j)) :
    adjacentRectangleRadical B hij Y
      ((permutedShape B (Equiv.swap i j)).index i r)
      ((permutedShape B (Equiv.swap i j)).index j s) =
        Y (Fin.cast (adjacentRowSize B (Equiv.swap i j) rfl) r)
          (Fin.cast (adjacentColumnSize B (Equiv.swap i j) rfl) s) := by
  let C := permutedShape B (Equiv.swap i j)
  let a := adjacentInvertedPair B hij
  refine (C.radicalMatrix_apply_upper F.Carrier _ a.1.2 r s).trans ?_
  refine (dite_eq_left a.2).trans ?_
  change Y (adjacentInversionCoordinates B hij ⟨a, (r, s)⟩).1
      (adjacentInversionCoordinates B hij ⟨a, (r, s)⟩).2 = _
  rfl

set_option maxHeartbeats 850000 in
/-- The adjacent intertwining integral over the inversion coordinates is the weak
integral over the rectangle with the same field Haar measure. -/
theorem intertwiningIntegral_adjacentRectangle {T : F.TopologicalData}
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    (hν : letI := T.topology; letI := borel F.Carrier; SigmaFinite ν.measure)
    (hij : i.val + 1 = j.val) (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)
    {A : InducedMap T B π s (permutedBlocks (Equiv.swap i j) π)
        (permutedParameter (Equiv.swap i j) s)} :
    letI := T.topology
    letI := borel F.Carrier
    IsIntertwiningIntegral ν.measure (Equiv.swap i j) π s A →
      ∀ (f : induced T B π s) (g : GeneralLinear N F.Carrier),
        SmoothWeakIntegral.HasIntegral (embeddedInducing T B π s).representation
          (rectangularMeasure ν (B.size j) (B.size i))
          (fun Y => inducedEval (π := π) (s := s) f ((weylRepresentative B (Equiv.swap i j))⁻¹ *
            adjacentRectangleRadical B hij Y * g))
          ((tensorReindex π (Equiv.swap i j)).symm (inducedEval
            (π := permutedBlocks (Equiv.swap i j) π) (s := permutedParameter (Equiv.swap i j) s)
            (A f) g)) := by
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let := hν
  intro hA f g
  let E := adjacentRectangle B (F := F) hij
  refine (SmoothWeakIntegral.hasIntegral_measurePreserving_equiv_iff E
    (measurePreserving_adjacentRectangle B ν hij) _ _).mpr ?_
  have hr : ∀ x, adjacentRectangleRadical B hij (E x) = inversionRadical B (Equiv.swap i j) x := by
    intro x
    unfold adjacentRectangleRadical
    apply congrArg (inversionRadical (F := F) B (Equiv.swap i j))
    funext a
    change x ((adjacentInversionCoordinates B hij).symm (adjacentInversionCoordinates B hij a)) =
      x a
    rw [Equiv.symm_apply_apply]
  simpa only [hr, inversionArgument] using intertwiningIntegral_coordinates ν.measure
    (Equiv.swap i j) π s hA f g

private theorem adjacentBound (hij : i.val + 1 = j.val) : i.val + 1 < B.length :=
  hij ▸ j.isLt

private theorem adjacentBoundPermuted (hij : i.val + 1 = j.val) :
    i.val + 1 < (permutedShape B (Equiv.swap i j)).length :=
  adjacentBound B hij

/-- The two adjacent slots occupy the same interval before and after the swap. -/
theorem adjacentMerge_permutedShape (hij : i.val + 1 = j.val) :
    (permutedShape B (Equiv.swap i j)).adjacentMerge i.val (adjacentBoundPermuted B hij) =
      B.adjacentMerge i.val (adjacentBound B hij) := by
  have hj : (⟨i.val + 1, adjacentBound B hij⟩ : Fin B.length) = j := Fin.ext hij
  have ht : B.adjacentSwap i.val (adjacentBound B hij) = Equiv.swap i j := by
    unfold BlockShape.adjacentSwap
    rw [hj]
  have hinv : (Equiv.swap i j)⁻¹ = Equiv.swap i j := Equiv.symm_swap i j
  simpa only [ht, permutedShape, hinv] using
    B.adjacentMerge_permute_adjacentSwap i.val (adjacentBound B hij)

private theorem collapse_adjacentSwap (hij : i.val + 1 = j.val) (b : Fin B.length) :
    B.adjacentCollapse i.val (adjacentBound B hij) (Equiv.swap i j b) =
      B.adjacentCollapse i.val (adjacentBound B hij) b := by
  have hc : B.adjacentCollapse i.val (adjacentBound B hij) i =
      B.adjacentCollapse i.val (adjacentBound B hij) j :=
    (B.adjacentCollapse_eq_iff i.val (adjacentBound B hij) i j).2
      (Or.inr (Or.inl ⟨rfl, hij.symm⟩))
  by_cases hi : b = i
  · subst b
    rw [Equiv.swap_apply_left, hc]
  by_cases hj : b = j
  · subst b
    rw [Equiv.swap_apply_right, hc]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem blockIndex_adjacentCoordinatePerm (hij : i.val + 1 = j.val) (a : Fin N) :
    blockIndex (B.adjacentMerge i.val (adjacentBound B hij))
      (coordinatePerm B (Equiv.swap i j) a) =
      blockIndex (B.adjacentMerge i.val (adjacentBound B hij)) a := by
  let C := permutedShape B (Equiv.swap i j)
  let hC : i.val + 1 < C.length := adjacentBoundPermuted B hij
  let τ := coordinatePerm B (Equiv.swap i j)
  let b := blockIndex B a
  apply Fin.ext
  calc
    (blockIndex (B.adjacentMerge i.val (adjacentBound B hij)) (τ a)).val =
        (blockIndex (C.adjacentMerge i.val hC) (τ a)).val :=
      congrArg (fun D : BlockShape N => (blockIndex D (τ a)).val)
        (adjacentMerge_permutedShape B hij).symm
    _ = (C.adjacentCollapse i.val hC (Equiv.swap i j b)).val :=
      congrArg Fin.val ((C.blockIndex_adjacentMerge i.val hC (τ a)).trans
        (congrArg (C.adjacentCollapse i.val hC) (blockIndex_coordinatePerm B (Equiv.swap i j) a)))
    _ = (B.adjacentCollapse i.val (adjacentBound B hij) (Equiv.swap i j b)).val := rfl
    _ = (blockIndex (B.adjacentMerge i.val (adjacentBound B hij)) a).val :=
      congrArg Fin.val ((collapse_adjacentSwap B hij b).trans
        (B.blockIndex_adjacentMerge i.val (adjacentBound B hij) a).symm)

private theorem mem_leviSubgroup_of_blockIndex_entries (C : BlockShape N)
    {g : GeneralLinear N F.Carrier}
    (hg : ∀ a b, blockIndex C a ≠ blockIndex C b → g a b = 0) :
    g ∈ C.leviSubgroup F.Carrier := by
  have hg' (k l : Fin C.length) (a : Fin (C.size k)) (b : Fin (C.size l)) (hkl : k ≠ l) :
      g (C.index k a) (C.index l b) = 0 :=
    hg _ _ (by simpa only [blockIndex_index] using hkl)
  have hp : g ∈ C.parabolic F.Carrier :=
    (C.mem_parabolic_iff F.Carrier g).2 fun k l a b hkl => hg' k l a b hkl.ne'
  refine ⟨C.leviProjection F.Carrier ⟨g, hp⟩, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro x y
  obtain ⟨⟨k, a⟩, rfl⟩ := C.indexEquiv.surjective x
  obtain ⟨⟨l, b⟩, rfl⟩ := C.indexEquiv.surjective y
  change C.leviEmbedding F.Carrier (C.leviProjection F.Carrier ⟨g, hp⟩)
    (C.index k a) (C.index l b) = g (C.index k a) (C.index l b)
  by_cases hkl : k = l
  · subst l
    rw [C.leviEmbedding_apply_same, BlockShape.leviProjection_apply]
  · rw [C.leviEmbedding_apply_ne _ _ _ _ hkl, hg' k l a b hkl]

/-- The signed lift of the adjacent swap lies in the Levi of the merged shape. -/
theorem weylRepresentative_mem_adjacentMergeLevi (hij : i.val + 1 = j.val) :
    weylRepresentative (F := F) B (Equiv.swap i j) ∈
      (B.adjacentMerge i.val (adjacentBound B hij)).leviSubgroup F.Carrier := by
  apply mem_leviSubgroup_of_blockIndex_entries
  intro a b hab
  have hne : coordinatePerm B (Equiv.swap i j) b ≠ a := by
    rintro rfl
    exact hab (blockIndex_adjacentCoordinatePerm B hij b)
  rw [weylRepresentative_adjacent B hij]
  change (((permutation N F.Carrier (coordinatePerm B (Equiv.swap i j))) :
    Matrix (Fin N) (Fin N) F.Carrier) *
    (B.blockScalar F.Carrier (adjacentLiftSigns (F := F) B i j) :
      Matrix (Fin N) (Fin N) F.Carrier)) a b = 0
  rw [B.coe_blockScalar, Matrix.mul_diagonal, permutation_entry, ite_eq_right hne, zero_mul]

/-- Every point of the adjacent inversion radical lies in the same merged Levi. -/
theorem inversionRadical_mem_adjacentMergeLevi (hij : i.val + 1 = j.val)
    (x : InversionCoordinates B (Equiv.swap i j) → F.Carrier) :
    inversionRadical B (Equiv.swap i j) x ∈
      (B.adjacentMerge i.val (adjacentBound B hij)).leviSubgroup F.Carrier := by
  let C := permutedShape B (Equiv.swap i j)
  let hC : i.val + 1 < C.length := adjacentBoundPermuted B hij
  rw [← adjacentMerge_permutedShape B hij]
  apply mem_leviSubgroup_of_blockIndex_entries
  intro a b hab
  obtain ⟨⟨k, r⟩, rfl⟩ := C.indexEquiv.surjective a
  obtain ⟨⟨l, s⟩, rfl⟩ := C.indexEquiv.surjective b
  have hc : C.adjacentCollapse i.val hC k ≠ C.adjacentCollapse i.val hC l := fun he =>
    hab ((C.blockIndex_adjacentMerge_index i.val hC k r).trans
      (he.trans (C.blockIndex_adjacentMerge_index i.val hC l s).symm))
  have hne : k ≠ l := fun h => hc (congrArg _ h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine (C.radicalMatrix_apply_upper F.Carrier _ hlt r s).trans ?_
    refine dite_eq_right (fun hs => hc ?_)
    have he := eq_adjacentInvertedPair B hij (⟨⟨(k, l), hlt⟩, hs⟩)
    have hkl : (k, l) = (i, j) :=
      congrArg (fun a : InvertedPair B (Equiv.swap i j) => a.1.1) he
    exact (C.adjacentCollapse_eq_iff i.val hC k l).2
      (Or.inr (Or.inl ⟨congrArg Fin.val (congrArg Prod.fst hkl),
        (congrArg Fin.val (congrArg Prod.snd hkl)).trans hij.symm⟩))
  · exact C.radicalMatrix_apply_lower _ _ hgt r s

end Langlands.NormalizedIntertwining
