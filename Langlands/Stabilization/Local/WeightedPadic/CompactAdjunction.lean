import Langlands.Representation.Plancherel.ActualCommonLeviCompactNorm

/-! # Compact Hermitian adjunction for a common-Levi pair -/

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

/-- For irreducible, admissible inducing data with invariant positive form, the
reverse compact operator is adjoint to the forward one up to a single nonzero
factor on a principal open subset of the unitary parameters. -/
def CompactAdjunctionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (hG : IsConnectedReductive G)
    (A : SmoothRep.{0,u,v} ℂ (levi χ)) (_hi : A.IsIrreducible) (_ha : A.IsAdmissible)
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
  ∃ k : ℂ, k ≠ 0 ∧ ∃ a : unramifiedRegularFunctions (normCharacters χ), a ≠ 0 ∧
    ∀ z : unitaryUnramifiedCharacters (normCharacters χ), a.val (unitaryParameter χ z) ≠ 0 →
    ∃ (hz : unitaryParameter χ z ∈ p.regularRegion) (hz' : unitaryParameter χ z ∈ q.regularRegion),
    ∀ (x : CompactInductionPicture (commonDecomposition χ ψ hψ) K A)
      (y : CompactInductionPicture (commonDecomposition χ ψ' hψ') K A),
    compactPictureHermitianPairing (commonDecomposition χ ψ hψ) K hK A b
        (q.presentation.continuedOperator ⟨unitaryParameter χ z,hz'⟩ y) x =
      k * compactPictureHermitianPairing (commonDecomposition χ ψ' hψ') K hK A b y
        (p.presentation.continuedOperator ⟨unitaryParameter χ z,hz⟩ x)

#check CompactAdjunctionStatement

end Langlands.Stabilization.Local.WeightedPadic.StandardChart
