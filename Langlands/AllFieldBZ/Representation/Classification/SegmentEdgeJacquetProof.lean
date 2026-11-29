import Langlands.AllFieldBZ.Representation.Classification.SegmentEdgeJacquetStatement
import Langlands.AllFieldBZ.Representation.CuspidalSupport.JacquetVanishingHelpers
import Langlands.AllFieldBZ.Representation.CuspidalSupport.AssociatedGeometricPiecesEquivalenceProof
import Langlands.AllFieldBZ.Representation.Geometric.GeometricLemmaProof
import Langlands.Representation.Classification.SegmentEdgeJacquetReduction
import Langlands.Representation.Parabolic.LocalFieldRefinedJacquetTensorProof

/-!
# The Jacquet filtration after an adjacent block merge, over every local field

Let `Γ` merge blocks `k` and `k + 1` of a block shape `B` in which no two blocks
fit together into one block. Evaluating the geometric lemma for `(Γ, B)`
(`Langlands.AllFieldBZ.Geometric.padicGeometricLemma`) at the external tensor of
the factors `Y_j`, the refined Jacquet tensor formula and the vanishing of the
other proper Jacquet modules of the `Y_j` make every grade zero whose
representative does not conjugate the Levi of `B` onto itself. Deleting those
grades leaves the grades of the retained representatives, each equivalent to
the Weyl transport of `σ_0 ⊠ ⋯ ⊠ σ_(m-1)`. This proves
`Langlands.AllFieldBZ.Classification.SegmentEdgeJacquetFiltration`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AllFieldBZ.Classification.SegmentEdge

open Langlands.GeneralLinear CategoryTheory
open Langlands.Geometric (BlockRefinement refinedLevi refinedLeviEquiv sourceLevi
  intersectionTransportFunctor subgroupEqualityFunctor MinimalRepresentatives IsMinimalRepresentative)
open Langlands.CuspidalSupport (ConjugatesLevi MinimalConjugatingPermutations transport
  isSmooth_transport subgroupEqualityFunctor_subsingleton subgroupEqualityEquiv objectFiltrationAt)
open Langlands.Classification.SegmentEdge (piTensorProduct_subsingleton refinedToLevi
  leviEmbedding_refinedToLevi subgroupEqualityCompEquiv intersectionTransportEquivOf
  sourceLevi_merge_eq_top exists_bad_block_of_not_conjugatesLevi retainedEquiv
  eq_adjacentRefinement_of_conjugatesLevi uniform_size_lt)
open Langlands.AllFieldBZ.Geometric (GeometricLemmaTheorem geometricPieceFunctor padicGeometricLemma)
open Langlands.AllFieldBZ.CuspidalSupport (normalizedRefinedInductionFunctor_subsingleton
  fullRefinedInductionEquiv)

universe uF uV uW

section Pieces

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- The upper normalized refined Jacquet module of an external tensor product
vanishes when one factor Jacquet module vanishes. -/
theorem refinedJacquet_external_subsingleton {n : ℕ} (B : BlockShape n)
    (S : BlockRefinement B) :
    letI := T.topology
    ∀ (Y : ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size i) F.Carrier))
      (j : Fin B.length),
      Subsingleton ((T.normalizedJacquetFunctor (S j)).obj (Y j)) →
      Subsingleton ((T.normalizedRefinedJacquetFunctor B S).obj
        (FiniteTensor.externalSmoothObject Y)) := by
  let := T.topology
  intro Y j hj
  have h1 : Subsingleton ((S j).JacquetModule (Y j).obj.ρ) := hj
  have h2 : Subsingleton (PiTensorProduct ℂ (fun i => (S i).JacquetModule (Y i).obj.ρ)) :=
    piTensorProduct_subsingleton j
  let e := (RefinedJacquetTensor.localFieldRefinedJacquetTensor.{uF, uV}
    F.Carrier T n B S (fun i => (Y i).obj)).some.1
  exact e.injective.subsingleton

/-- A geometric piece vanishes when its inner refined Jacquet module vanishes. -/
theorem geometricPiece_subsingleton {n : ℕ} (B C : BlockShape n) (w : Equiv.Perm (Fin n))
    (S : BlockRefinement B) (R : BlockRefinement C)
    (hS : sourceLevi F.Carrier B C w = refinedLevi F.Carrier B S)
    (hR : sourceLevi F.Carrier C B w⁻¹ = refinedLevi F.Carrier C R) :
    letI := T.topology
    ∀ A : SmoothRep.{0, uF, uV} ℂ (B.Levi F.Carrier),
      Subsingleton ((T.normalizedRefinedJacquetFunctor B S).obj A) →
      Subsingleton ((geometricPieceFunctor T B C w S R hS hR).obj A) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro A hJ
  let J := (T.normalizedRefinedJacquetFunctor B S).obj A
  let J' := (subgroupEqualityFunctor _ _ hS.symm).obj J
  have hJ' : Subsingleton J' := subgroupEqualityFunctor_subsingleton _ _ _ J
  let W := (intersectionTransportFunctor F.Carrier B C w).obj J'
  have hW : Subsingleton W := hJ'
  let W' := (subgroupEqualityFunctor _ _ hR).obj W
  have hW' : Subsingleton W' := subgroupEqualityFunctor_subsingleton _ _ _ W
  exact normalizedRefinedInductionFunctor_subsingleton F T C R W' hW'

variable {n : ℕ} (B : BlockShape n) (k : ℕ) (hk : k + 1 < B.length)

/-- The upper normalized adjacent refined Jacquet module of the merged factors,
when each factor Jacquet module is the tensor product of the original block
factors, is the tensor product of all block factors pulled back along
`refinedToLevi`. -/
def mergedJacquetEquiv
    (A : ∀ j, Rep.{uW} ℂ (GeneralLinear ((B.adjacentMerge k hk).size j) F.Carrier))
    {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (V i))
    (H : ∀ j, (T.normalizedJacquet (B.adjacentRefinement k hk j) (A j).ρ).Equiv
      (FiniteTensor.external (fun t => ρ (B.adjacentBlockEquiv k hk ⟨j, t⟩)))) :
    Representation.Equiv
      (T.normalizedRefinedJacquet (B.adjacentMerge k hk) (B.adjacentRefinement k hk)
        (FiniteTensor.external fun j => (A j).ρ))
      ((FiniteTensor.external ρ).comp (refinedToLevi B k hk)) := by
  let C := B.adjacentMerge k hk
  let S := B.adjacentRefinement k hk
  let p := (refinedLeviEquiv F.Carrier C S).symm.toMonoidHom
  let e := (RefinedJacquetTensor.localFieldRefinedJacquetTensor.{uF, uW}
    F.Carrier T n C S A).some.1
  let f := FiniteTensorFiltration.compCongr (FiniteTensorFiltration.externalCongr H) p
  let g := FiniteTensorFiltration.compCongr
    (FiniteTensor.regroupEquiv (B.adjacentBlockEquiv k hk) ρ).symm p
  exact e.trans (f.trans g)

set_option maxHeartbeats 1600000 in
/-- A geometric piece of a Levi-conjugating permutation with adjacent source
refinement is the Weyl transport of the tensor product of the block factors. -/
theorem geometricPiece_equiv_of_conjugates :
    letI := T.topology
    ∀ (σ : ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size i) F.Carrier))
      (Y : ∀ j, SmoothRep.{0, uF, uW} ℂ
        (GeneralLinear ((B.adjacentMerge k hk).size j) F.Carrier)),
      (∀ j, Nonempty (((T.normalizedJacquetFunctor (B.adjacentRefinement k hk j)).obj
          (Y j)).representation.Equiv
        (FiniteTensor.externalSmoothObject (fun t =>
          σ (B.adjacentBlockEquiv k hk ⟨j, t⟩))).representation)) →
      ∀ (w : Equiv.Perm (Fin n)) (hw : ConjugatesLevi (F := F.Carrier) B B w)
        (S : BlockRefinement (B.adjacentMerge k hk)) (R : BlockRefinement B)
        (hS : sourceLevi F.Carrier (B.adjacentMerge k hk) B w =
          refinedLevi F.Carrier (B.adjacentMerge k hk) S)
        (hR : sourceLevi F.Carrier B (B.adjacentMerge k hk) w⁻¹ = refinedLevi F.Carrier B R),
        S = B.adjacentRefinement k hk →
        Nonempty (((geometricPieceFunctor T (B.adjacentMerge k hk) B w S R hS hR).obj
            (FiniteTensor.externalSmoothObject Y)).ρ.Equiv
          (transport B B w hw (FiniteTensor.externalSmoothObject σ).representation)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro σ Y H2 w hw S R hS hR hSeq
  subst hSeq
  have H2' : ∀ j, (T.normalizedJacquet (B.adjacentRefinement k hk j) (Y j).obj.ρ).Equiv
      (FiniteTensor.external (fun t => (σ (B.adjacentBlockEquiv k hk ⟨j, t⟩)).obj.ρ)) :=
    fun j => (H2 j).some
  have eJ := mergedJacquetEquiv T B k hk (fun j => (Y j).obj) (fun i => (σ i).obj.ρ) H2'
  let J := (T.normalizedRefinedJacquetFunctor (B.adjacentMerge k hk)
    (B.adjacentRefinement k hk)).obj (FiniteTensor.externalSmoothObject Y)
  let ρσ := (FiniteTensor.externalSmoothObject σ).representation
  have eJ0 : J.representation.Equiv (ρσ.comp (refinedToLevi B k hk)) := eJ
  let J' := (subgroupEqualityFunctor _ _ hS.symm).obj J
  let ψ := (refinedToLevi (F := F.Carrier) B k hk).comp
    (MulEquiv.subgroupCongr hS.symm).symm.toMonoidHom
  have hψ : ∀ x, B.leviEmbedding F.Carrier (ψ x) =
      (B.adjacentMerge k hk).leviEmbedding F.Carrier x.val :=
    fun x => leviEmbedding_refinedToLevi B k hk ((MulEquiv.subgroupCongr hS.symm).symm x)
  have eJ' : J'.representation.Equiv (ρσ.comp ψ) :=
    subgroupEqualityCompEquiv _ _ hS.symm J ρσ (refinedToLevi B k hk) eJ0
  let τ := transport B B w hw ρσ
  let Q := (intersectionTransportFunctor F.Carrier (B.adjacentMerge k hk) B w).obj J'
  have eQ : Q.representation.Equiv
      (τ.comp (sourceLevi F.Carrier B (B.adjacentMerge k hk) w⁻¹).subtype) :=
    intersectionTransportEquivOf (B.adjacentMerge k hk) B B w hw ψ hψ J'.representation ρσ eJ'
  let Q' := (subgroupEqualityFunctor _ _ hR).obj Q
  have eQ' : Q'.representation.Equiv (τ.comp (refinedLevi F.Carrier B R).subtype) :=
    subgroupEqualityEquiv _ _ hR Q τ eQ
  have hfullR : refinedLevi F.Carrier B R = ⊤ :=
    hR.symm.trans (sourceLevi_merge_eq_top B k hk w hw)
  have hτ : IsSmooth τ :=
    isSmooth_transport B B w hw (FiniteTensor.externalSmoothObject σ).isSmooth
  change Nonempty ((T.normalizedRefinedInduced B R Q'.representation).Equiv τ)
  exact ⟨fullRefinedInductionEquiv T B R hfullR Q'.representation τ eQ' hτ⟩

end Pieces

section Assembly

variable (F : LocalFieldPackage.{uF}) (T : F.TopologicalData)

set_option maxHeartbeats 1600000 in
/-- The merged-slot filtration for a general block shape in which no two blocks
fit together into one block, from the geometric lemma for `(Γ, B)`. -/
theorem edgeFiltration_of_geometricLemma {n : ℕ} (B : BlockShape n) (k : ℕ)
    (hk : k + 1 < B.length)
    (hsize : ∀ c c' d : Fin B.length, c ≠ c' → B.size d < B.size c + B.size c')
    (hgeo : GeometricLemmaTheorem.{uF, uW} T (B.adjacentMerge k hk) B) :
    letI := T.topology
    ∀ (σ : ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size i) F.Carrier))
      (Y : ∀ j, SmoothRep.{0, uF, uW} ℂ
        (GeneralLinear ((B.adjacentMerge k hk).size j) F.Carrier)),
      (∀ j (D : BlockShape ((B.adjacentMerge k hk).size j)),
        1 < D.length → D ≠ B.adjacentRefinement k hk j →
          Subsingleton ((T.normalizedJacquetFunctor D).obj (Y j))) →
      (∀ j, Nonempty (((T.normalizedJacquetFunctor (B.adjacentRefinement k hk j)).obj
          (Y j)).representation.Equiv
        (FiniteTensor.externalSmoothObject (fun t =>
          σ (B.adjacentBlockEquiv k hk ⟨j, t⟩))).representation)) →
      ∃ (N : ℕ) (e : Fin N ≃ {v : MinimalConjugatingPermutations (F := F.Carrier) B B //
            IsMinimalRepresentative (B.adjacentMerge k hk) B v.val.val})
        (s : ObjectRepFiltration (Rep.of ((T.normalizedJacquetFunctor B).obj
            ((T.normalizedProductInductionFunctor (B.adjacentMerge k hk)).obj Y)).representation) N),
        ∀ i, Nonempty ((s.gradedRepresentation i).ρ.Equiv
          (transport B B (e i).val.val.val (e i).val.property
            (FiniteTensor.externalSmoothObject σ).representation)) := by
  let := T.topology
  intro σ Y H1 H2
  obtain ⟨S, R, hS, hR, m, e, order, s, hs⟩ := hgeo
  let enum : Fin m ≃ MinimalRepresentatives (B.adjacentMerge k hk) B := order.trans e
  let ρY := FiniteTensor.externalSmoothObject Y
  let evaluated := objectFiltrationAt s ρY
  have graded (i : Fin m) :
      Nonempty ((evaluated.gradedRepresentation i).ρ.Equiv
        ((geometricPieceFunctor T (B.adjacentMerge k hk) B (enum i).val (S (enum i))
          (R (enum i)) (hS (enum i)).2.1 (hR (enum i)).2.1).obj ρY).ρ) := by
    obtain ⟨iso⟩ := hs i
    exact ⟨Representation.equivOfIso (iso.app ρY)⟩
  let P : Fin m → Prop := fun i => ConjugatesLevi (F := F.Carrier) B B (enum i).val
  have zero (i : Fin m) (hi : ¬ P i) : Subsingleton (evaluated.gradedRepresentation i) := by
    obtain ⟨j, hj1, hj2⟩ := exists_bad_block_of_not_conjugatesLevi B k hk hsize
      (enum i).val (S (enum i)) (hS (enum i)).2.1 hi
    have hJ := refinedJacquet_external_subsingleton T (B.adjacentMerge k hk) (S (enum i)) Y j
      (H1 j (S (enum i) j) hj1 hj2)
    have hP := geometricPiece_subsingleton T (B.adjacentMerge k hk) B (enum i).val
      (S (enum i)) (R (enum i)) (hS (enum i)).2.1 (hR (enum i)).2.1 ρY hJ
    obtain ⟨f⟩ := graded i
    exact f.toLinearEquiv.injective.subsingleton
  obtain ⟨N, retained, t, ht⟩ :=
    ObjectRepFiltration.zeroFactorDeletionTheorem ℂ (B.Levi F.Carrier) _ m evaluated P zero
  let selected : {i : Fin m // P i} ≃
      {w : MinimalRepresentatives (B.adjacentMerge k hk) B //
        ConjugatesLevi (F := F.Carrier) B B w.val} :=
    enum.subtypeEquiv (fun _ => Iff.rfl)
  let indexing := (retained.trans selected).trans (retainedEquiv (F := F.Carrier) B k hk)
  refine ⟨N, indexing, t, fun j => ?_⟩
  obtain ⟨f⟩ := ht j
  obtain ⟨g⟩ := graded (retained j).val
  have hw : P (retained j).val := (retained j).property
  obtain ⟨h⟩ := geometricPiece_equiv_of_conjugates T B k hk σ Y H2
    (enum (retained j).val).val hw (S (enum (retained j).val)) (R (enum (retained j).val))
    (hS (enum (retained j).val)).2.1 (hR (enum (retained j).val)).2.1
    (eq_adjacentRefinement_of_conjugatesLevi B k hk _ _ (hS (enum (retained j).val)).2.1 hw)
  exact ⟨(f.trans g).trans h⟩

/-- `SegmentEdgeJacquetFiltration` from the geometric lemma for every adjacent
merge of a uniform shape. -/
theorem segmentEdgeJacquetFiltration_of_geometricLemma
    (hgeo : ∀ (m r : ℕ) (hr : 0 < r) (k : ℕ)
      (hk : k + 1 < (BlockShape.uniform m r hr).length),
      GeometricLemmaTheorem.{uF, uW} T ((BlockShape.uniform m r hr).adjacentMerge k hk)
        (BlockShape.uniform m r hr)) :
    SegmentEdgeJacquetFiltration.{uF, uV, uW} F T := by
  intro m r hr k hk
  exact edgeFiltration_of_geometricLemma F T (BlockShape.uniform m r hr) k hk
    (uniform_size_lt m r hr) (hgeo m r hr k hk)

/-- The equal-block Jacquet filtration of a product with an adjacent slot
replacement, over an arbitrary nonarchimedean local field. -/
theorem segmentEdgeJacquetFiltration : SegmentEdgeJacquetFiltration.{uF, uV, uW} F T := by
  apply segmentEdgeJacquetFiltration_of_geometricLemma
  intro m r hr k hk
  have hm : 0 < m * r := Nat.mul_pos (by
    have : k + 1 < m := hk
    omega) hr
  exact padicGeometricLemma.{uF, uW} F T (m * r) hm _ _

end Assembly

end Langlands.AllFieldBZ.Classification.SegmentEdge
