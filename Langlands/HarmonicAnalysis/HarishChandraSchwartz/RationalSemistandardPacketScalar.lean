import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceDensityTransportReduction

/-! # The canonical scalar in the semistandard packet density -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open DynamicOppositeStandardIntertwining RationalPlancherelDensity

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
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
  {p : SemistandardSpectralIndex i} {r : CocharacterPresentation hG p}
  {π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)}
  (s : OrbitPacketData r π)

set_option hygiene false in
local notation "χ" => r.hom
set_option hygiene false in
local notation "M" => parameterScheme χ
set_option hygiene false in
local notation "hM" => parameterScheme_isConnectedReductive χ hG

set_option maxHeartbeats 1600000 in
/-- The source packet uses the displayed opposite continuations and their
canonical round-trip scalar at its original compact scale. -/
def OrbitPacketData.oppositeScalarData :
    OppositeScalarData χ s.reflection s.centralCharacters hG s.compact s.isCompact
      s.factorization s.oppositeFactorization (SmoothRep.pullback r.literalLeviHomeomorph π.obj) :=
  ⟨s.forward, s.reverse, s.forwardDomain, s.forwardOpen, s.forwardNonempty, s.forwardContained,
    s.reverseDomain, s.reverseOpen, s.reverseNonempty, s.reverseContained,
    s.irreducibleDomain, s.irreducibleOpen, s.irreducibleNonempty, s.irreducible⟩

variable (m : LeviModel p) (Z : Subgroup (levi p)) [Z.Normal]
  (hZ : Z ≤ Subgroup.center (levi p)) [MeasurableSpace (levi p ⧸ Z)]
  (mu : Measure (levi p ⧸ Z)) [mu.IsHaarMeasure]
  (hsq : IsSquareIntegrableModCentralSubgroup Z hZ π.obj.representation mu)

set_option maxHeartbeats 1600000 in
/-- On the unitary parameter space the orbit density is the scalar inverse
evaluated at the restricted character, times the fixed Plancherel constant. -/
theorem OrbitPacketData.orbitDensity_orbitMap_eq_scalar
    (z : unitaryUnramifiedCharacters m.normCharacters) :
    SourceForm.orbitDensity hG m r π Z hZ mu hsq s
      (discreteSeriesOrbitMap Z hZ mu m.normCharacters (discreteSeriesClass Z hZ mu π hsq) z) =
    (plancherelDensityConstant i r.cocharacter s.compact s.isCompact : ℂ) *
      rationalUnitaryValue M hM s.oppositeScalarData.scalar⁻¹ s.inverseRegular
        (SourceDensity.characterRestrict m r z) := by
  rw [SourceForm.orbitDensity, SourceDensity.orbitPlancherelWeight_orbitMap, plancherelWeight_eq]
  rfl

end Langlands.HarishChandraSchwartz.RationalSemistandard
