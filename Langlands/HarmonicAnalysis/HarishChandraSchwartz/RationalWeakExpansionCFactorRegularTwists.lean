import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionMapsOn
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularOrdinaryLength

/-! # The unitary twists at which all signed c-factors are regular

`cFactorRegularTwists` is the set of unitary unramified twists of `π` at which, for every Weyl
index, both signed continued c-factors are regular: the factor attached to `ζ'` for `π`, and the
factor attached to `−ζ'` for the contragredient of `π`. Membership does not include regularity for
the normalizer (`regularUnitaryTwists`), which the `On` statements assume separately. The signed
c-factors are not the full operator `c_{P'|P}(s, ·)` on the product compact pictures: the `On`
statements quantify separately over extensions `CExtensionAt` of that operator regular at the twist.

Under the hypotheses of `WeakJacquetRegularMapsOnStatement`, the component maps of the weak
constant term exist at every twist that lies in `regularUnitaryTwists` and in this set. With the
ordinary length bound as a further premise, the weak Jacquet decompositions
(`WeakJacquetRegularDecompositionOnStatement`) hold at the same twists. -/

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
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "M₁" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I) ν₀
set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "uM" => isClosed_standardUnipotentPoints i ν (rootSet i ν I)

attribute [local instance] DynamicInducedOrbit.dynamicInducedOrbitMeasurableSpace
  DynamicInducedOrbit.dynamicInducedOrbitBorelSpace
  DynamicInducedOrbit.dynamicInducedOrbitParabolicLocallyCompact

set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "𝐋" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
set_option hygiene false in
local notation "dL" => decomposition χs
set_option hygiene false in
local notation "uL" => radical_isClosed χs
set_option hygiene false in
local notation "νL" => leviNormCharacters χs
set_option hygiene false in
local notation "σ" => lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn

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
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (PG : DynamicInducedOrbit.DensityPackage i ζ hRefl hCST hG
    (SmoothRep.pullback (standardLeviDynamicHomeomorph hG hi hν I hζ) π.obj))
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {qA : A.toGrp ⟶ T.toGrp}
  (hA : IsCompatibleStandardSplitComponent i ν (rootSet i ν I') A qA)
  (R : Representatives i ν (rootSet i ν I) (rootSet i ν I'))
  (PM : ∀ s : WeylIndex i ν (rootSet i ν I) (rootSet i ν I'),
    LowerDensityPackage hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) π hRefl hCST)
  (Q : unitaryUnramifiedCharacters νM → Prop)

set_option hygiene false in
local notation "K'(" s ")" => lowerK hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) hRefl hCST π
  (PM s)
set_option hygiene false in
local notation "hK'(" s ")" => lowerK_isCompact hG hi hν I I' hζ (R.normalizer s) (R.levi_le s)
  hRefl hCST π (PM s)
set_option hygiene false in
local notation "hPK'(" s ")" => lowerPackage_iwasawa hG hi hν I I' hζ (R.normalizer s)
  (R.levi_le s) hRefl hCST π (PM s)


/-- **The unitary twists at which all signed c-factors are regular.** A unitary unramified twist
`χ` of `π` belongs to this set when, for every Weyl index `s` with representative
`R.normalizer s`, both signed continued c-factors of `s` are regular at `χ`
(`CFactorRegularAt`): the factor attached to `ζ'` for `π` at the parameter of `χ`, and the factor
attached to `−ζ'` for the contragredient of `π` at the inverse parameter. Membership does not
include regularity for the normalizer (`regularUnitaryTwists`), nor any extension of the full
operator `c_{P'|P}(s, ·)`. -/
def cFactorRegularTwists (χ : unitaryUnramifiedCharacters νM) : Prop :=
  ∀ s : WeylIndex i ν (rootSet i ν I) (rootSet i ν I'),
    CFactorRegularAt hG hi hν I I' hζ hζ' (R.normalizer s) (R.levi_le s) K hKc hPK π χ

set_option linter.overlappingInstances false in
omit [BorelSpace (M₁ ⧸ CM)] in
set_option maxHeartbeats 4000000 in
/-- The component maps of the weak constant term: under the hypotheses of
`WeakJacquetRegularMapsOnStatement`, they exist at every twist that lies in `regularUnitaryTwists`
and in `cFactorRegularTwists`. -/
theorem weakJacquetRegularMapsOn_cFactorRegularTwists [BorelSpace (M₁ ⧸ CM)] :
    WeakJacquetRegularMapsOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hRefl hCST PG hA
      R PM (cFactorRegularTwists hG hi hν I I' hζ hζ' hKc hPK π R) :=
  weakJacquetRegularMapsOn_of_cFactorRegular hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hRefl hCST
    PG hA R PM _ (fun _ h => h)

set_option linter.overlappingInstances false in
omit [BorelSpace (M₁ ⧸ CM)] in
set_option maxHeartbeats 4000000 in
/-- The ordinary length bound gives the weak Jacquet decompositions: under the hypotheses of
`WeakJacquetRegularDecompositionOnStatement`, they hold at every twist that lies in
`regularUnitaryTwists` and in `cFactorRegularTwists`. The proof combines the component maps with
the length bound for both Jacquet modules, whose opposite half follows from the ordinary one. -/
theorem weakJacquetRegularDecompositionOn_cFactorRegularTwists_of_ordinary
    [BorelSpace (M₁ ⧸ CM)]
    (hOrd : WeakJacquetRegularOrdinaryLengthStatement hG hi hν I I' hζ' sc hs π mu hA) :
    WeakJacquetRegularDecompositionOnStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hRefl hCST
      PG hA R PM (cFactorRegularTwists hG hi hν I I' hζ hζ' hKc hPK π R) :=
  weakJacquetRegularDecompositionOn_of_maps_length hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hRefl
    hCST PG hA R PM _
    (weakJacquetRegularMapsOn_cFactorRegularTwists hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hRefl
      hCST PG hA R PM)
    (weakJacquetRegularLength_of_ordinary hG hi hν I I' hζ' sc hs π mu hA hOrd)

end Assembly

end Langlands.HarishChandraSchwartz.WeakExpansion
