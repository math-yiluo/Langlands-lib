import Langlands.Representation.Plancherel.ActualCommonLeviCompactNorm

/-! # Fixed Hermitian tests for both directions of a common-Levi pair -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open Plancherel
open Aubert.General Aubert.General.RepresentedParabolic Induction
open CompactInduction
open Plancherel Plancherel.DynamicOppositeStandardIntertwining
open Plancherel.DynamicCommonLeviComposition Plancherel.DynamicCommonLeviCompact
open Plancherel.DynamicCommonLeviContinuation Plancherel.ActualCommonLeviTensor
open Plancherel.ActualCommonLeviCompactTensor Plancherel.ActualCommonLeviV3

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2 dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel leviLocallyCompact parabolicLocallyCompact
universe u v

/-- A single pair of compact vectors tests both continued standard operators.
Each coefficient is a nonzero constant on its own regular region. -/
def HermitianTestsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (hG : IsConnectedReductive G)
    (A : SmoothRep.{0,u,v} ℂ (levi χ)) [Nontrivial A]
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
    (hψK : ∀ g : rationalPoints G, ∃ p : parabolic ψ, ∃ k : K, g = p.val * k.val)
    (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
    (hψ'K : ∀ g : rationalPoints G, ∃ p : parabolic ψ', ∃ k : K, g = p.val * k.val)
    (p : ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A)
    (q : ContinuedPair χ hG K hK ψ' hψ' hψ'K ψ hψ hψK A)
    (b : InvariantPositiveForm A.representation),
  ∃ (f : CompactInductionPicture (commonDecomposition χ ψ hψ) K A)
    (g : CompactInductionPicture (commonDecomposition χ ψ' hψ') K A)
    (c d : ℂ), c ≠ 0 ∧ d ≠ 0 ∧
    (∀ z : p.regularRegion, compactPictureHermitianPairing (commonDecomposition χ ψ' hψ') K hK
      A b g (p.presentation.continuedOperator z f) = c) ∧
    (∀ z : q.regularRegion, compactPictureHermitianPairing (commonDecomposition χ ψ hψ) K hK
      A b f (q.presentation.continuedOperator z g) = d)

#check HermitianTestsStatement

end Langlands.Stabilization.Local.WeightedPadic.StandardChart
