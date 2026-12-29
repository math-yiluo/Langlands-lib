import Langlands.Endoscopy.TwistedAubert.RowDirection
import Langlands.Representation.CuspidalSupport.BlockPermutationTensor
import Langlands.Representation.Geometric.FlattenedIntersectionTransport
import Langlands.Representation.Geometric.ParabolicOrbitInductionTransport
import Langlands.Representation.Geometric.WholeLeviPieceTransport
import Langlands.Representation.Exponents.CuspidalInductionJacquetConstituentConditional
import Langlands.Representation.Parabolic.ComposedFlattenedInductionProof
import Langlands.Representation.Parabolic.RefinementInductionTransitivityProof
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalStages

/-! # Induction of a whole geometric piece in the sorted column model -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.RowAssignment
open GeneralLinear Geometric CuspidalSupport NormalizedIntertwining Parabolic
open CuspidalInductionJacquetConstituent
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
    {n : ℕ} {B C : BlockShape n} (x : RowAssignment B C)

set_option backward.isDefEq.respectTransparency.types false

/-- The source Jacquet step for the whole cell has full refined Levi. -/
theorem source_full {K : Type*} [Field K] (S : BlockRefinement B)
    (hS : sourceLevi K B C x.cell.val.val = refinedLevi K B S) :
    refinedLevi K B S = ⊤ := by
  apply top_unique
  intro m _
  apply (leviEmbedding_mem_flattenedLevi_iff B S m).mp
  rw [x.source_shape S hS]
  exact ⟨m,rfl⟩

variable (T)

/-- Induce a transported tensor to the zero-parameter model with the
specified new ordering of the blocks. -/
def transportInduced (e : Equiv.Perm (Fin B.length))
    (D : BlockShape n) (w : Equiv.Perm (Fin n))
    (hD : D = permutedShape B e) (hw : w = B.blockPermutation e⁻¹)
    (h : ConjugatesLevi (F := F.Carrier) B D w) (π : Blocks.{u,v} T B) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    (T.normalizedParabolicInduced D (transport B D w h
      (B.blockTensor (fun i => (π i).representation)))).Equiv
      (induced T (permutedShape B e) (permutedBlocks e π) 0).representation := by
  subst D w
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  exact (T.normalizedParabolicInducedEquiv _
    (blockPermutationTensorEquiv B e⁻¹ h (fun i => (π i).representation))).trans
    (T.normalizedProductInducedEquiv (permutedShape B e)
      (fun i => (zeroTwistEquiv T (permutedBlocks e π) i).symm))

set_option maxHeartbeats 1200000 in
theorem transportInduced_eval (e : Equiv.Perm (Fin B.length))
    (D : BlockShape n) (w : Equiv.Perm (Fin n))
    (hD : D = permutedShape B e) (hw : w = B.blockPermutation e⁻¹)
    (h : ConjugatesLevi (F := F.Carrier) B D w) (π : Blocks.{u,v} T B) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ f g, inducedEval (transportInduced T e D w hD hw h π f) g =
      PiTensorProduct.reindex ℂ (fun i => (π i : Type v)) e (Induction.eval _ _ f g) := by
  subst D w
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro f g
  let y := PiTensorProduct.reindex ℂ (fun i => (π i : Type v)) e (Induction.eval _ _ f g)
  change PiTensorProduct.map (fun i => (LinearEquiv.refl ℂ
    (permutedBlocks e π i : Type v)).toLinearMap) y = y
  rw [show (fun i => (LinearEquiv.refl ℂ (permutedBlocks e π i : Type v)).toLinearMap) =
    fun i => LinearMap.id from rfl, PiTensorProduct.map_id]
  rfl

variable (S : BlockRefinement B) (R : BlockRefinement C)
    (hS : sourceLevi F.Carrier B C x.cell.val.val = refinedLevi F.Carrier B S)
    (hR : sourceLevi F.Carrier C B x.cell.val.val⁻¹ = refinedLevi F.Carrier C R)

/-- Use pullback on both subgroups, retaining the linear space of the
source Jacquet quotient through both relabelings. -/
def coefficient :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    SmoothRep.{0,u,v} ℂ (B.Levi F.Carrier) →
      SmoothRep.{0,u,v} ℂ (refinedLevi F.Carrier C R) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro A
  let J := (T.normalizedRefinedJacquetFunctor B S).obj A
  let U := (smoothPullbackFunctor (MulEquiv.subgroupCongr hS).toMonoidHom
    (continuous_subtype_val.subtype_mk _)).obj J
  let V := (intersectionTransportFunctor F.Carrier B C x.cell.val.val).obj U
  exact (smoothPullbackFunctor (MulEquiv.subgroupCongr hR.symm).toMonoidHom
    (continuous_subtype_val.subtype_mk _)).obj V

set_option maxHeartbeats 1200000 in
/-- Pull the middle coefficient of the geometric piece onto the fine target
Levi and identify it with ordinary Weyl transport of the input. -/
def transportedCoefficient
    (hw : ConjugatesLevi (F := F.Carrier) (B.flatten S) (C.flatten R) x.cell.val.val) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ A : SmoothRep.{0,u,v} ℂ (B.Levi F.Carrier),
    let M := x.coefficient T S R hS hR A
    Representation.Equiv (M.representation.comp (flattenedLeviEquiv F.Carrier C R).toMonoidHom)
      (transport B (C.flatten R) x.cell.val.val
        (conjugatesLevi_of_full B (C.flatten R) S (x.source_full S hS) _ hw) A.representation) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro A M
  let he := x.source_full S hS
  let e := fullRefinedJacquetEquiv T B S he A.representation
  let h := conjugatesLevi_of_full B (C.flatten R) S he _ hw
  refine Representation.Equiv.mk e.toLinearEquiv (fun m => ?_)
  let y := flattenedLeviEquiv F.Carrier C R m
  let z := (MulEquiv.subgroupCongr hS)
    ((intersectionLeviConjugation F.Carrier B C x.cell.val.val).symm
      ((MulEquiv.subgroupCongr hR.symm) y))
  have hz : z.val =
      (leviConjugation B (C.flatten R) x.cell.val.val h).symm m := by
    apply B.leviEmbedding_injective F.Carrier
    change B.leviEmbedding F.Carrier
      ((intersectionLeviConjugation F.Carrier B C x.cell.val.val).symm
        ((MulEquiv.subgroupCongr hR.symm) y)).val = _
    rw [intersectionLeviConjugation_symm_embedding,leviConjugation_symm_embedding]
    change (permutation n F.Carrier x.cell.val.val)⁻¹ *
      C.leviEmbedding F.Carrier (flattenedLeviEquiv F.Carrier C R m).val *
        permutation n F.Carrier x.cell.val.val = _
    rw [flattenedLeviEquiv_embedding]
  change e.toLinearEquiv.toLinearMap ∘ₗ T.normalizedRefinedJacquet B S A.representation z =
    A.representation ((leviConjugation B (C.flatten R) x.cell.val.val h).symm m) ∘ₗ
      e.toLinearEquiv.toLinearMap
  rw [← hz]
  exact e.isIntertwining' z

set_option maxHeartbeats 1800000 in
/-- Induction in stages, the full source Jacquet quotient and tensor
reindexing give an equivalence of actual representations. -/
def geometricInduction (π : Blocks.{u,max u v} T B) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.generalLinearTopologicalGroup n
    (T.normalizedParabolicInduced C
      (T.normalizedRefinedInduced C R
        (x.coefficient T S R hS hR (FiniteTensor.externalSmoothObject π)).representation)).Equiv
      (induced T (permutedShape B x.order) (permutedBlocks x.order π) 0).representation := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearTopologicalGroup n
  let A := FiniteTensor.externalSmoothObject π
  let M := x.coefficient T S R hS hR A
  let hw := conjugatesLevi_flattened_intersections F.Carrier B C x.cell.val.val S R hS hR
  let e₁ := SmoothRep.equivOfIso
    ((normalizedRefinementInductionTransitivity.{u,max u v} F T C R).choose.app M)
  let e₂ := (composedFlattenedInduction.{u,max u v} p F T n C R M M.representation).choose
  let e₃ := T.normalizedParabolicInducedEquiv (C.flatten R)
    (x.transportedCoefficient T S R hS hR hw A)
  let e₄ := transportInduced T x.order (C.flatten R) x.cell.val.val (x.target_shape R hR)
    x.cell_permutation (conjugatesLevi_of_full B _ S (x.source_full S hS) _ hw) π
  exact e₁.trans (e₂.trans (e₃.trans e₄))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The value at an ambient point is the inner value at one, lifted out of
the trivial Jacquet quotient and reindexed in sorted order. -/
theorem geometricInduction_eval (π : Blocks.{u,max u v} T B) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.generalLinearTopologicalGroup n
    letI := T.leviTopologicalGroup C
    ∀ f (g : GeneralLinear n F.Carrier),
    inducedEval (π := permutedBlocks x.order π) (s := 0)
      ((x.geometricInduction T S R hS hR π).toLinearEquiv f) g =
      PiTensorProduct.reindex ℂ (fun i => (π i : Type (max u v))) x.order
        (fullRefinedJacquetEquiv T B S (x.source_full S hS)
          (blockTensorRepresentation T B π)
          ((f.val.val g).val.val (1 : C.Levi F.Carrier))) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearTopologicalGroup n
  let := T.leviTopologicalGroup C
  intro f g
  let A := FiniteTensor.externalSmoothObject π
  let M := x.coefficient T S R hS hR A
  let hw := conjugatesLevi_flattened_intersections F.Carrier B C x.cell.val.val S R hS hR
  let e₁ := SmoothRep.equivOfIso
    ((normalizedRefinementInductionTransitivity.{u,max u v} F T C R).choose.app M)
  let e₂ := (composedFlattenedInduction.{u,max u v} p F T n C R M M.representation).choose
  let e₃ := T.normalizedParabolicInducedEquiv (C.flatten R)
    (x.transportedCoefficient T S R hS hR hw A)
  have he := transportInduced_eval T x.order (C.flatten R) x.cell.val.val (x.target_shape R hR)
    x.cell_permutation (conjugatesLevi_of_full B _ S (x.source_full S hS) _ hw) π
    (e₃ (e₂ (e₁ f))) g
  refine he.trans ?_
  apply congrArg (PiTensorProduct.reindex ℂ (fun i => (π i : Type (max u v))) x.order)
  apply congrArg (fullRefinedJacquetEquiv T B S (x.source_full S hS)
    (blockTensorRepresentation T B π))
  exact ((composedFlattenedInduction.{u,max u v} p F T n C R M M.representation).choose_spec.1
    (e₁ f) g).trans ((normalizedRefinementInductionTransitivity.{u,max u v}
      F T C R).choose_spec.1 M f g)

end Langlands.Endoscopy.TwistedAubert.RowAssignment
