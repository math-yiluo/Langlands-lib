import Langlands.Representation.Exponents.StandardUnitaryInducedJacquetNorms
import Langlands.Representation.Plancherel.ActualCommonLeviReindexedOperators

/-! # Reindexing normalized induction on a common Levi -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel.StandardIntertwining

open Aubert.General Aubert.General.RepresentedParabolic
open DynamicOppositeStandardIntertwining DynamicCommonLeviComposition

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ ξ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hξ : Dynamic.centralizer ξ = Dynamic.centralizer χ)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))

private theorem subgroupCongrContinuous_symm_coe {X : Type*} [Group X] [TopologicalSpace X]
    {H K : Subgroup X} (h : H = K) (x : K) :
    (((RepresentedParabolic.subgroupCongrContinuous h).symm x : H) : X) = x :=
  rfl

private def pullbackEquivOfEq {M N : Type u} [Group M] [TopologicalSpace M] [Group N]
    [TopologicalSpace N] {f g : N ≃ₜ* M} (h : f = g) (A : SmoothRep.{0, u, uV} ℂ M) :
    (SmoothRep.pullback f A).representation.Equiv (SmoothRep.pullback g A).representation := by
  subst h
  exact Representation.Equiv.refl _

set_option maxHeartbeats 400000 in
/-- The two Levi anchors of a fixed parabolic give equivalent normalized
inductions under the literal identity of their Levi point subgroups. -/
def commonLeviNormalizedInductionReindex :
    ((normalizedInductionFunctor (commonDecomposition χ ψ hψ) (radical_isClosed ψ)).obj
      A).representation.Equiv
    ((normalizedInductionFunctor (commonDecomposition ξ ψ (hψ.trans hξ.symm))
      (radical_isClosed ψ)).obj (changeRepresentation χ ξ hξ A)).representation := by
  let d' := commonDecomposition ξ ψ (hψ.trans hξ.symm)
  let hU := radical_isClosed ψ
  let e : levi χ = levi ξ := (congrArg SubgroupFunctor.rationalPointSubgroup hξ).symm
  have hf : (RepresentedParabolic.subgroupCongrContinuous e).symm = (leviChange χ ξ hξ).symm := by
    apply ContinuousMulEquiv.ext
    intro m
    apply Subtype.ext
    have h2 := leviChange_apply_coe χ ξ hξ ((leviChange χ ξ hξ).symm m)
    rw [ContinuousMulEquiv.apply_symm_apply] at h2
    exact (subgroupCongrContinuous_symm_coe e m).trans h2
  exact (normalizedInductionSubgroupCongrEquiv (commonDecomposition χ ψ hψ) hU d' hU rfl e rfl
    A).trans (normalizedInductionEquivOfEquiv d' hU (pullbackEquivOfEq hf A))

end Langlands.Plancherel.StandardIntertwining
