import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakPacketDecayInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegrabilityProof

/-! # Reduction of the common-Levi weak-packet estimate

The finite expansion on the character torus and the bound for a discrete-series packet on
one Levi imply the bound for the weak-term packet on the common Levi.
-/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj ENNReal NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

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
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

variable {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d
set_option hygiene false in
local notation "Model" p:max => chosenLeviModel p
set_option hygiene false in
local notation "Chars" p:max => unitaryUnramifiedCharacters (chosenLeviModel p).normCharacters
set_option hygiene false in
local notation "center" t:max => (Model t.1).splitCenter (a t.1)
set_option hygiene false in
local notation "central" t:max => (Model t.1).splitCenter_le_center (a t.1) (ha t.1)
set_option hygiene false in
local notation "rep" t:max => orbitRepresentative (Model t.1) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "sq" t:max =>
  orbitRepresentative_isSquareIntegrable (Model t.1) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "baseClass" t:max => discreteSeriesClass (center t) (central t) (mu t.1) (rep t) (sq t)

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- Waldspurger's weak-packet bound on the common Levi follows from the torus expansion
of the weighted weak terms and rapid decay of the discrete-series packets on the Levi. -/
theorem commonLeviWeakPacketDecayStatement_of_inputs
    (hExpansion : CommonLeviWeakTermExpansionStatement C hindex Q hK hPK ρ hi)
    (hLevi : LeviDiscreteSeriesWavePacketDecayStatement.{u, uV} a ha mu ν K ρ hi) :
    CommonLeviWeakPacketDecayStatement C hindex Q hK hPK ρ hi := by
  intro hν hρ hSpecial hCompact hHaar hSchwartz τ hτ t q hq s Y r
  obtain ⟨n, θ, φ, π, c, hSurj, hSmooth, hSquare, hExpand⟩ :=
    hExpansion hν hρ hSpecial hCompact hHaar hSchwartz τ hτ t q hq Y
  let characterMeasure := SourceMeasure.unitaryCharacterHaar (Model t.1) (a t.1) (ha t.1) (hindex t.1)
  let twistMeasure (k : Fin n) : Measure (Chars q) := Measure.map (θ k) characterMeasure
  let orbitMap := discreteSeriesOrbitMap (center t) (central t) (mu t.1)
    (Model t.1).normCharacters (baseClass t)
  let scale : ℝ≥0∞ := (Nat.card (discreteSeriesStabilizer (center t) (central t) (mu t.1)
    (Model t.1).normCharacters (baseClass t)) : ℝ≥0∞)⁻¹
  let : Finite (discreteSeriesStabilizer (center t) (central t) (mu t.1)
      (Model t.1).normCharacters (baseClass t)) :=
    SourceMeasure.finite_literalDiscreteSeriesStabilizer (Model t.1) (a t.1) (ha t.1)
      (hindex t.1) (mu t.1) (baseClass t)
  have hMeasure : GlobalSynthesis.componentOrbitMeasure a ha mu hindex t =
      scale • Measure.map orbitMap characterMeasure :=
    SourceMeasure.normalizedOrbitMeasure_eq_smul_map (Model t.1) (a t.1) (ha t.1)
      (hindex t.1) (mu t.1) (baseClass t)
  have hOrbitMap : Continuous orbitMap :=
    continuous_discreteSeriesOrbitMap (center t) (central t) (mu t.1)
      (Model t.1).normCharacters (baseClass t)
  have hθ (k : Fin n) : Measurable (θ k) := (θ k).continuous.measurable
  have hFinite (k : Fin n) : IsFiniteMeasure (twistMeasure k) :=
    characterMeasure.isFiniteMeasure_map (θ k)
  have hInvariant (k : Fin n) : (twistMeasure k).IsMulLeftInvariant :=
    isMulLeftInvariant_map (θ k).toMonoidHom.toMulHom (hθ k) (hSurj k)
  let summand : Fin n → (levi q) → (Chars q) → ℂ := fun k x z =>
    φ k z * (((z : levi q →ₜ* ℂˣ) x : ℂˣ) : ℂ) * coefficientTensorMap (π k).obj (c k) x
  have hTerm (k : Fin n) (x : levi q) : Continuous (summand k x) := by
    have hφ : Continuous (φ k) := by
      simpa only [Function.comp_def, ContinuousMulEquiv.symm_apply_apply] using
        (hSmooth k).continuous.comp (map_continuous (Model q).unitaryCoordinates)
    exact (hφ.mul (Units.continuous_val.comp
      ((continuous_eval_const x).comp continuous_subtype_val))).mul
        continuous_const
  let : CompactSpace (Chars t.1) :=
    (Model t.1).unitaryCoordinates.symm.toHomeomorph.compactSpace
  have hBound (k : Fin n) := hLevi hν hρ hSpecial q s (π k) inferInstance (hSquare k) (c k)
    (twistMeasure k) (hFinite k) (hInvariant k) (φ k) (hSmooth k) r
  choose A hA using hBound
  refine ⟨scale.toReal * (∑ k, A k), fun x => ?_⟩
  let integrand : (GlobalForm.OrbitPoint a ha mu t) → ℂ := fun ω =>
    GlobalForm.componentDensity hG a ha mu C.presentation Q t ω *
      oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) x
  have hDensity : Continuous (GlobalForm.componentDensity hG a ha mu C.presentation Q t) :=
    SourceForm.continuous_orbitDensity hG (Model t.1) (C.presentation t.1) (rep t)
      (center t) (central t) (mu t.1) (sq t) (Q t)
  have hIntegrand : Continuous integrand :=
    hDensity.mul (continuous_oppositeWeakConstantTerm C hi τ hτ t q Y x)
  have hIntegral : (∫ ω, integrand ω ∂(GlobalSynthesis.componentOrbitMeasure a ha mu hindex t)) =
      scale.toReal • (∑ k, (∫ z, summand k x z ∂(twistMeasure k))) := by
    rw [hMeasure, integral_smul_measure,
      integral_map hOrbitMap.measurable.aemeasurable hIntegrand.aestronglyMeasurable]
    congr 1
    calc
      (∫ χ, integrand (orbitMap χ) ∂characterMeasure) =
          ∫ χ, (∑ k, summand k x (θ k χ)) ∂characterMeasure :=
        integral_congr_ae (Filter.Eventually.of_forall fun χ => hExpand χ x)
      _ = ∑ k, (∫ χ, summand k x (θ k χ) ∂characterMeasure) := by
        apply integral_finsetSum
        intro k _
        exact Continuous.integrable_of_hasCompactSupport ((hTerm k x).comp (θ k).continuous)
          (HasCompactSupport.of_compactSpace _)
      _ = ∑ k, (∫ z, summand k x z ∂(twistMeasure k)) := by
        apply Finset.sum_congr rfl
        intro k _
        exact (integral_map (hθ k).aemeasurable (hTerm k x).aestronglyMeasurable).symm
  change ‖∫ ω, integrand ω ∂(GlobalSynthesis.componentOrbitMeasure a ha mu hindex t)‖ ≤ _
  rw [hIntegral, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hA k x))
    ENNReal.toReal_nonneg |>.trans_eq ?_
  simp only [← Finset.sum_mul, mul_assoc]

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
