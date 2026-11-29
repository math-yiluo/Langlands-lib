import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionDensityNonzero
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionTargets
import Langlands.Representation.Plancherel.SquareIntegrableCentralPullback
import Langlands.Representation.Plancherel.RationalPlancherelConstantFinite

/-! # Nonvanishing of the upper rational Plancherel density -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalDynamicSource RationalPointFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] targetsAmbientAffine targetsLeviAffineHom targetsLeviAffine
  targetsLeviFiniteType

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

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ Standard.leviScheme i ν (rootSet i ν I)) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "𝐌" => RationalPointFamily.levi i ν I
set_option hygiene false in
local notation "χG" => CommGroupScheme.groupHom ζ ≫ i
set_option hygiene false in
local notation "eG" => standardLeviDynamicHomeomorph hG hi hν I hζ
set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs
set_option hygiene false in
local notation "C" => (CM).comap (eG).toMonoidHom

include hs in
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
set_option maxHeartbeats 600000 in
private theorem upperCentral_isActualSplitCenter : ActualCommonLeviV3.IsActualSplitCenter χG C := by
  let j := standardLeviParameterIso hG hi hν I hζ
  let s := sc ≫ j.inv
  refine ⟨Tc, s, hs.comp_iso j.symm, ?_⟩
  have hpoint (y : rationalPoints Tc.toGrp) :
      eG (parameterHomeomorph χG (rationalPoints.map s y)) =
        leviRationalPointHomeomorph i ν I (rationalPoints.map sc y) := by
    have hcomp : rationalPoints.map j.hom (rationalPoints.map s y) = rationalPoints.map sc y := by
      change rationalPoints.map j.hom (rationalPoints.map (sc ≫ j.inv) y) = _
      rw [← rationalPoints_map_comp_apply, Category.assoc, j.inv_hom_id, Category.comp_id]
    exact (leviRationalPointHomeomorph_map_standardLeviParameterIso hG hi hν I hζ
      (rationalPoints.map s y)).symm.trans (congrArg (leviRationalPointHomeomorph i ν I) hcomp)
  rw [← MonoidHom.range_comp]
  ext x
  change eG x ∈ CM ↔ _
  rw [rationalLeviSplitCenter, ← MonoidHom.range_comp]
  change (∃ y, leviRationalPointHomeomorph i ν I (rationalPoints.map sc y) = eG x) ↔
    (∃ y, parameterHomeomorph χG (rationalPoints.map s y) = x)
  exact exists_congr fun y => (congrArg (· = eG x) (hpoint y)).symm.to_iff.trans
    (eG).injective.eq_iff

variable [(CM).Normal] [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mu : Measure (𝐌 ⧸ CM)) [mu.IsHaarMeasure]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (PG : DynamicInducedOrbit.DensityPackage i ζ hRefl hCST hG (SmoothRep.pullback eG π.obj))

set_option maxHeartbeats 1000000 in
/-- The upper density package of a square-integrable standard-Levi representation
has nonzero rational Plancherel density. -/
theorem upperPackageDensity_ne_zero_of_squareIntegrable
    (hsq : IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu) :
    packageDensity PG ≠ 0 := by
  let : MeasurableSpace (levi χG ⧸ C) := borel _
  let : BorelSpace (levi χG ⧸ C) := ⟨rfl⟩
  let A := SmoothRep.pullback eG π.obj
  have hA : A.representation.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff π.obj.representation eG).mpr π.property.1
  have hC := centralSubgroup_comap_le_center eG CM hCM
  let muG := centralSubgroupPullbackMeasure eG CM mu
  have hsqG : IsSquareIntegrableModCentralSubgroup C hC A.representation muG :=
    isSquareIntegrableModCentralSubgroup_pullback eG CM mu hCM π.obj.representation hsq
  have hj : PG.canonicalScalar ≠ 0 := PG.canonicalScalar_ne_zero_of_squareIntegrable C hC muG
    hsqG hA (upperCentral_isActualSplitCenter hG hi hν I hζ sc hs)
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  exact (not_congr (RationalPlancherelDensity.plancherelDensity_eq_zero_iff i ζ hRefl hCST hG
    PG.K PG.hK PG.hPK PG.hOppK A PG.p PG.q PG.hneForward PG.hDForwardΩ PG.hneReverse
    PG.hDReverseΩ PG.hne PG.hirr (rankOneGammaProduct_ne_top_of_isSplitTorus i ζ PG.K PG.hK hi.1.1))).mpr hj

end Langlands.HarishChandraSchwartz.WeakExpansion
