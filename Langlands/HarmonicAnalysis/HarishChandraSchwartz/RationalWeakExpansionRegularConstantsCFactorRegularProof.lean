import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularConstantsCFactorRegular
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryRegularIdentity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularTestVectorData
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionLowerInducedRegularProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularOrdinaryLengthProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularConstantsReduction

/-! # The constants of the regular-point weak expansion equal `1` at the factor-regular twists

`weakExpansionRegularConstantsCFactorRegular` proves
`WeakExpansionRegularConstantsCFactorRegularStatement` (Waldspurger V.1.1, (3) and (4)). The weak
Jacquet decompositions at the factor-regular twists are
`weakJacquetRegularDecompositionOn_cFactorRegularTwists_of_ordinary`. The test vectors come from
the dual-identity data of `weakExpansionRegularTestVectorDataOn_cFactorRegularTwists`. -/

noncomputable section

set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily Langlands.Jacquet

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  cFamilyAmbientAffine cFamilyLeviAffineHom cFamilyLeviAffine cFamilyLeviFiniteType
  DynamicInducedOrbit.dynamicInducedOrbitMeasurableSpace
  DynamicInducedOrbit.dynamicInducedOrbitBorelSpace
  DynamicInducedOrbit.dynamicInducedOrbitParabolicLocallyCompact

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I

variable {K : OpenSubgroup (rationalPoints G)} (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))

variable {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ Standard.leviScheme i ν (rootSet i ν I)) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc

variable [(CM).Normal]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mu : Measure (𝐌 ⧸ CM)) [mu.IsHaarMeasure]
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (PG : DynamicInducedOrbit.DensityPackage i ζ hRefl hCST hG
    (SmoothRep.pullback (standardLeviDynamicHomeomorph hG hi hν I hζ) π.obj))
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {qA : A.toGrp ⟶ T.toGrp}
  (hA : IsCompatibleStandardSplitComponent i ν (rootSet i ν I') A qA)
  (R : Representatives i ν (rootSet i ν I) (rootSet i ν I'))
  (PM : ∀ s : WeylIndex i ν (rootSet i ν I) (rootSet i ν I'),
    LowerDensityPackage hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) π hRefl hCST)

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 8000000 in
/-- **Dual-identity data at the factor-regular twists.** In the setting of
`WeakExpansionRegularConstantsStatement`, at every regular unitary twist `χ` at which both signed
continued c-factors of every Weyl index are regular (`cFactorRegularTwists`), the lower
coefficients of every family of extensions of the c-functions satisfy `AverageTestDualIdentity`
at every Weyl index. -/
theorem weakExpansionRegularTestVectorDataOn_cFactorRegularTwists [BorelSpace (𝐌 ⧸ CM)] :
    WeakExpansionRegularTestVectorDataOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hRefl
      hCST PG hA R PM (cFactorRegularTwists hG hi hν I I' hζ hζ' hKc hPK π R) := by
  intro hsq _ hspec hlift hN χ hχ hQ C K₀ B hB _ _ s
  obtain ⟨hadm, hirr, -, ψ, hψ, hscalar⟩ := lowerInducedLevi_family_of_regular hG hi hν I I' hζ
    sc hs π mu hA R (lowerInducedRegular hG hi hν I I' hζ sc hs π mu) hsq χ hχ
  exact averageTestDualIdentity_of_cFactorRegularAt hG hi hν I I' hζ (R.normalizer s)
    (R.levi_le s) hζ' K hKc hRefl hCST hPK π (PM s) sc hs mu hsq hspec (hlift s) (hN s).lower hB
    hA (C s) (hadm s) (hirr s) ⟨ψ s, hψ s, hscalar s⟩ (hQ s)

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 8000000 in
/-- **The constants of the weak expansion equal `1` at the factor-regular twists**
(Waldspurger V.1.1, (3) and (4)): `WeakExpansionRegularConstantsCFactorRegularStatement`
holds. -/
theorem weakExpansionRegularConstantsCFactorRegular [BorelSpace (𝐌 ⧸ CM)] :
    WeakExpansionRegularConstantsCFactorRegularStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
      hRefl hCST PG hA R PM :=
  weakExpansionRegularConstantsOn_of_steps hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hRefl hCST PG
    hA R PM _
    (weakJacquetRegularDecompositionOn_cFactorRegularTwists_of_ordinary hG hi hν I I' hζ hζ' hKc
      hPK sc hs π mu hRefl hCST PG hA R PM
      (weakJacquetRegularOrdinaryLength hG hi hν I I' hζ' sc hs π mu hA))
    (weakExpansionRegularTestVectorOn_of_data hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hRefl hCST
      PG hA R PM _
      (weakExpansionRegularTestVectorDataOn_cFactorRegularTwists hG hi hν I I' hζ hζ' hKc hPK sc
        hs π mu hRefl hCST PG hA R PM))

end Langlands.HarishChandraSchwartz.WeakExpansion
