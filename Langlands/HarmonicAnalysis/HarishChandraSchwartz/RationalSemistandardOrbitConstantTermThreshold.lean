import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitConstantTermThresholdProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitUniformAnnihilators
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketOppositeThresholdProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSpecialPacketCompact
import Langlands.Representation.Jacquet.StandardDynamicConstantTerm

/-! # A common chamber threshold for semistandard orbit coefficients -/

noncomputable section

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

universe u uV

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.BruhatTits.SpecialCompact
open Langlands.GroupScheme Langlands.Jacquet Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d
set_option hygiene false in
local notation "Model" t:max => chosenLeviModel t.1
set_option hygiene false in
local notation "rep" t:max => orbitRepresentative (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "sq" t:max => orbitRepresentative_isSquareIntegrable
  (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "center" t:max => (Model t).splitCenter (a t.1)
set_option hygiene false in
local notation "central" t:max => (Model t).splitCenter_le_center (a t.1) (ha t.1)
set_option hygiene false in
local notation "act" t:max => SourceForm.smoothAction (Model t) (d t.1) (rep t)

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] in
/-- The full constant-term identity on a shifted chamber has one threshold for all
parameters of an actual semistandard coefficient section. The target cocharacter is standard
in the chamber used in the identity. -/
theorem exists_semistandardOrbitConstantTermThreshold (hi : IsMaximalSplitTorus i)
    {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
    {J : Set (characterLattice S)} {ζ : cocharacterLattice S}
    (hζ : IsStandardCocharacter i ν J ζ)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hχ : χ = CommGroupScheme.groupHom ζ ≫ i) (hM : standardLevi i ν J = Dynamic.centralizer χ)
    (τ : Fˣ) (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0))
    (t : Theta) (Y : Sections t) :
    letI := hG.smooth
    let e := standardLeviDynamicEquiv χ hM
    ∃ b : ℝ, 0 < b ∧ ∀ (ω : GlobalForm.OrbitPoint a ha mu t)
        (m : standardLeviPoints i ν ∅), m ∈ rationalConstantTermThresholdRegion hG hi hν J b →
      C.componentCoefficient t Y ω (m : rationalPoints G) =
        standardHalfModulus i ν J (minimalLeviInclusion hG hi hν J m) *
          dynamicConstantTerm χ τ (C.componentCoefficient t Y ω)
            (e.symm (minimalLeviInclusion hG hi hν J m)) := by
  subst χ
  classical
  let := hG.smooth
  let model := Model t
  let π := rep t
  let : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  let : CompactSpace (Induction.LeftQuotient (parabolic t.1)) :=
    Induction.compactSpace_leftQuotient_of_compact_representatives (parabolic t.1)
      (d t.1).isCompact (fun g => by
        obtain ⟨p, k, hg⟩ := (d t.1).factorization g
        exact ⟨p, p.property, k, k.property, hg⟩)
  have hsm : IsSmooth (act t) := productInducedSmoothOrbitRepresentation_isSmooth
    (decomposition t.1) (isClosed_radical t.1) model.normCharacters π
    (d t.1).compact (isClosed_parabolic t.1) (d t.1).isCompact model.continuous_normCharacters
    (d t.1).projection_continuous (d t.1).factorization model.unitaryCoordinates.toMulEquiv
    model.unitaryCoordinates_hasLaurent
  obtain ⟨L, hL⟩ := hsm Y
  let H₁ := L.comap (MonoidHom.inl (rationalPoints G) (rationalPoints G))
    (continuous_id.prodMk continuous_const)
  let H₂ := L.comap (MonoidHom.inr (rationalPoints G) (rationalPoints G))
    (continuous_const.prodMk continuous_id)
  let H := (H₁ ⊓ H₂) ⊓ (d t.1).compact
  have hY₁ : ∀ g ∈ H.toSubgroup, (act t) (g, 1) Y = Y := fun g hg =>
    hL ⟨(g, 1), hg.1.1⟩
  have hY₂ : ∀ g ∈ H.toSubgroup, (act t) (1, g) Y = Y := fun g hg =>
    hL ⟨(1, g), hg.1.2⟩
  obtain ⟨K₀, hK₀, _, _, hsim, _, hcover⟩ := hasSpecialPacketCompact hi ν hG hν
  obtain ⟨B, hB, hBJ⟩ := hsim
  have hdata : ∀ J' : Set (characterLattice S),
      ∃ (M' : CommGroupScheme (Spec (CommRingCat.of F))) (p' : M'.toGrp ⟶ S.toGrp),
        J' ⊆ simpleRelativeRoots i ν →
          IsCompatibleStandardSplitComponent i ν J' M' p' ∧
          ∀ L ∈ B, StandardParabolicBasisMember i ν J' p' L := by
    intro J'
    by_cases hJ' : J' ⊆ simpleRelativeRoots i ν
    · obtain ⟨-, M', p', h₁, h₂⟩ := hBJ J' hJ'
      exact ⟨M', p', fun _ => ⟨h₁, h₂⟩⟩
    · exact ⟨S, 𝟙 _, fun h => absurd h hJ'⟩
  choose T' p' hT' using hdata
  have hstd : ∀ J' : Set (characterLattice S), ∃ ζ' : cocharacterLattice S,
      J' ⊆ simpleRelativeRoots i ν → IsStandardCocharacter i ν J' ζ' := by
    intro J'
    by_cases hJ' : J' ⊆ simpleRelativeRoots i ν
    · obtain ⟨ζ', hζ'⟩ := (standardCocharacter F G hG S i hi ν hν J' hJ').1
      exact ⟨ζ', fun _ => hζ'⟩
    · exact ⟨0, fun h => absurd h hJ'⟩
  choose ζ' hζ' using hstd
  obtain ⟨K₁, hK₁B, hK₁H⟩ := hB.2.mem_iff.mp H.mem_nhds_one
  let hA := (hT' J hζ.subset).1
  let hmem := (hT' J hζ.subset).2
  obtain ⟨K₂, _, hK₂le, hK₂⟩ := exists_constantTerm_dimension_threshold.{u, max u uV}
    hG hi hν hB T' p' (fun J' hJ' => (hT' J' hJ').1) (fun J' hJ' => (hT' J' hJ').2)
    ζ' hζ' hK₀ (hcover ∅ (Set.empty_subset _)) hζ.subset hA hζ hK₁B
  have hK₂K : K₂ ≤ (d t.1).compact.toSubgroup := fun x hx => (hK₁H (hK₂le hx)).2
  let V₀ := Induction.smoothInduced ((parabolic t.1).comap (d t.1).compact.toSubgroup.subtype)
    (compactPictureInducingRepresentation (decomposition t.1) (d t.1).compact π.obj)
  let D := Module.finrank ℂ (fixedVectors V₀ (K₂.comap (d t.1).compact.toSubgroup.subtype))
  obtain ⟨b, hb, hthr⟩ := hK₂ D
  refine ⟨b, hb, ?_⟩
  intro ω m hm
  obtain ⟨ψ, hψ⟩ := unitaryOrbitTwistRepresentative_surjective model.normCharacters π
    (center t) (central t) (mu t.1) (sq t) ω
  let R := unitaryOrbitTwistRepresentative model.normCharacters π ψ
  let I := (normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj R.val.obj
  have hI : I.IsAdmissible := normalizedInductionFunctor_obj_isAdmissible (decomposition t.1)
    (isClosed_radical t.1) (d t.1).projection_continuous _ R.val.property.2
  have hf : (⇑(C.componentCoefficient t Y ω) : rationalPoints G → ℂ) ∈ coefficientFunctionSpace I := by
    have key := componentCoefficient_mem_coefficientFunctionSpace C t Y R
    rw [show unitaryOrbitRepresentativeDiscreteSeriesOrbit model.normCharacters π
      (center t) (central t) (mu t.1) (sq t) R = ω from hψ] at key
    exact key
  have hspan := mem_span_fixedCoefficients_of_biInvariant _ (basisOpenSubgroup hB hK₁B)
    (hB.1 K₁ hK₁B).2.2.2 hf
    (fun k hk l hl g => componentCoefficient_biInvariant C t H.toSubgroup Y hY₁ hY₂ ω
      (hK₁H hk) (hK₁H hl) g)
  have hd := (finrank_fixedVectors_eq_of_equiv_comp hK₂K _ _
    (unramifiedNormalizedInductionCompactEquiv (decomposition t.1) (d t.1).compact
      (isClosed_radical t.1) (isClosed_parabolic t.1) (d t.1).isCompact (d t.1).factorization
      model.normCharacters model.continuous_normCharacters (d t.1).projection_continuous
      (unitaryUnramifiedInclusion model.normCharacters ψ) π.obj)).le
  have hτ' := dynamicConstantTerm_eq_standardConstantTerm hG hi hν hζ hB hA hmem
    I.representation hI hf τ hτ
  have hth := hthr I.representation hI hd (⇑(C.componentCoefficient t Y ω)) hspan m hm
  rw [hτ'.2]
  exact hth

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
