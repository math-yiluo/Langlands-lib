import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardProperOrbitSymmetry

/-! # Conull open sets in the twisting chart of a semistandard orbit -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.GlobalSynthesis

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  [∀ p, IsAffine (T p).X.left]
  (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme)
  (ha : ∀ p, IsSplitComponent (a p))
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, (rationalPoints.map (a p)).range.Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
  [∀ p, (mu p).IsHaarMeasure]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (t : RationalSemistandardTheta.{u, uV} a ha mu)

set_option hygiene false in
local notation "M" => chosenLeviModel t.1
set_option hygiene false in
local notation "C" => (M).splitCenter (a t.1)
set_option hygiene false in
local notation "hC" => (M).splitCenter_le_center (a t.1) (ha t.1)
set_option hygiene false in
local notation "ν" => (M).normCharacters
set_option hygiene false in
local notation "π" => orbitRepresentative M (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "hsq" => orbitRepresentative_isSquareIntegrable M (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "orbit" => discreteSeriesClass C hC (mu t.1) π hsq
set_option hygiene false in
local notation "twist" => discreteSeriesOrbitMap C hC (mu t.1) ν orbit
set_option hygiene false in
local notation "measure" => SourceMeasure.unitaryCharacterHaar M (a t.1) (ha t.1) (hindex t.1)

/-- Every orbit point in the image of a conull open parameter set has the
stated property almost everywhere for the actual component orbit measure. -/
theorem ae_componentOrbit_of_unitaryOpen
    {E : Set (unitaryUnramifiedCharacters ν)} (hE : IsOpen E)
    (hconull : ∀ᵐ z ∂measure, z ∈ E)
    {P : GlobalForm.OrbitPoint a ha mu t → Prop}
    (hP : ∀ z ∈ E, P (twist z)) :
    ∀ᵐ ω ∂componentOrbitMeasure a ha mu hindex t, P ω := by
  have : Finite (discreteSeriesStabilizer C hC (mu t.1) ν orbit) :=
    SourceMeasure.finite_literalDiscreteSeriesStabilizer M (a t.1) (ha t.1)
      (hindex t.1) (mu t.1) orbit
  let V := twist '' E
  have hV : MeasurableSet V :=
    ((isOpenQuotientMap_discreteSeriesOrbitMap C hC (mu t.1) ν orbit).isOpenMap E hE).measurableSet
  have hm := (continuous_discreteSeriesOrbitMap C hC (mu t.1) ν orbit).measurable
  have hmap : ∀ᵐ ω ∂Measure.map twist measure, ω ∈ V :=
    (ae_map_iff hm.aemeasurable hV).mpr (hconull.mono fun z hz => ⟨z, hz, rfl⟩)
  change ∀ᵐ ω ∂SourceMeasure.normalizedOrbitMeasure M (a t.1) (ha t.1)
    (hindex t.1) (mu t.1) orbit, P ω
  rw [SourceMeasure.normalizedOrbitMeasure_eq_smul_map]
  exact (Measure.ae_smul_measure hmap _).mono fun _ ⟨z, hz, he⟩ => he ▸ hP z hz

end Langlands.HarishChandraSchwartz.RationalSemistandard.GlobalSynthesis
