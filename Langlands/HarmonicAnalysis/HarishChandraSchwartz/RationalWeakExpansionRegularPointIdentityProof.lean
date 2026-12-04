import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionCFactorRegularTwists
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularOrdinaryLengthProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularConstantsCFactorRegularProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularContinuityCFactor

/-! # Proposition V.1.1 at a regular orbit point

`unweightedRegularPointIdentity` proves `UnweightedRegularPointIdentityStatement`, Waldspurger's
Proposition V.1.1 at a regular orbit point on the compact pictures. The identity is first proved
at the twists of `cFactorRegularTwists` (`unweightedRegularPointIdentityOn_cFactorRegularTwists`),
from the weak Jacquet decompositions there and the constants `1` of
`weakExpansionRegularConstantsCFactorRegular`; it then extends to every regular twist by the
continuity argument of `unweightedRegularPointIdentity_of_cFactorRegularOn`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open DynamicCommonLeviCompact DynamicCommonLeviContinuation
open DynamicOppositeCanonicalScalar ActualCommonLeviTensor Langlands.Jacquet

set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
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

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)

set_option hygiene false in
local notation "M₁" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}

attribute [local instance] DynamicInducedOrbit.dynamicInducedOrbitMeasurableSpace
  DynamicInducedOrbit.dynamicInducedOrbitBorelSpace
  DynamicInducedOrbit.dynamicInducedOrbitParabolicLocallyCompact

section Assembly

variable {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  {K : OpenSubgroup (rationalPoints G)} (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ Standard.leviScheme i ν (rootSet i ν I)) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs

variable [(CM).Normal]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := M₁))
  [MeasurableSpace (M₁ ⧸ CM)] [BorelSpace (M₁ ⧸ CM)]
  (mu : Measure (M₁ ⧸ CM)) [mu.IsHaarMeasure]
  (hsq : IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu)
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
omit [BorelSpace (M₁ ⧸ CM)] in
set_option maxHeartbeats 4000000 in
/-- **Proposition V.1.1 at the factor-regular twists.** The unweighted regular-point identity
holds at every twist of `cFactorRegularTwists`: there the weak Jacquet decompositions exist
(`weakJacquetRegularDecompositionOn_cFactorRegularTwists_of_ordinary`, with the ordinary length
bound `weakJacquetRegularOrdinaryLength`) and the constants of the expansion equal `1`
(`weakExpansionRegularConstantsCFactorRegular`). -/
theorem unweightedRegularPointIdentityOn_cFactorRegularTwists [BorelSpace (M₁ ⧸ CM)] :
    UnweightedRegularPointIdentityOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq hRefl
      hCST PG hA R PM (cFactorRegularTwists hG hi hν I I' hζ hζ' hKc hPK π R) :=
  unweightedRegularPointIdentityOn_of_pureTensors hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq
    hRefl hCST PG hA R PM _
    (unweightedRegularPureTensorIdentityOn_of_steps hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
      hRefl hCST PG hA R PM _
      (weakJacquetRegularDecompositionOn_cFactorRegularTwists_of_ordinary hG hi hν I I' hζ hζ' hKc
        hPK sc hs π mu hRefl hCST PG hA R PM
        (weakJacquetRegularOrdinaryLength hG hi hν I I' hζ' sc hs π mu hA))
      (weakExpansionRegularConstantsCFactorRegular hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hRefl
        hCST PG hA R PM))

set_option linter.overlappingInstances false in
omit [BorelSpace (M₁ ⧸ CM)] in
set_option maxHeartbeats 4000000 in
/-- **Proposition V.1.1 at a regular orbit point** (Waldspurger, Proposition V.1.1, on the compact
pictures). The identity at the factor-regular twists
(`unweightedRegularPointIdentityOn_cFactorRegularTwists`) extends to every regular twist by
`unweightedRegularPointIdentity_of_cFactorRegularOn`. -/
theorem unweightedRegularPointIdentity [BorelSpace (M₁ ⧸ CM)] :
    UnweightedRegularPointIdentityStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq hRefl
      hCST PG hA R PM :=
  unweightedRegularPointIdentity_of_cFactorRegularOn hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq
    hRefl hCST PG hA R PM
    (unweightedRegularPointIdentityOn_cFactorRegularTwists hG hi hν I I' hζ hζ' hKc hPK sc hs π
      mu hsq hRefl hCST PG hA R PM)

end Assembly

end Langlands.HarishChandraSchwartz.WeakExpansion
