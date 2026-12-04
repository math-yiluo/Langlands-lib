import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegrabilityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeakPacketSmoothCoefficientExpansion

/-! # Extending the common-Levi expansion to all unitary characters -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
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
local notation "twistAt" t:max =>
  discreteSeriesOrbitMap ((chosenLeviModel t.1).splitCenter (a t.1))
    ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
    (chosenLeviModel t.1).normCharacters
    (discreteSeriesClass ((chosenLeviModel t.1).splitCenter (a t.1))
      ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
      (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
      (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1)
        (mu t.1) t.2))

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))


variable (hi : IsMaximalSplitTorus i) (τ : Fˣ)
  (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0))
  (t : Theta) (q : SemistandardSpectralIndex i) (Y : Sections t)

set_option hygiene false in
local notation "weak" => fun (χ : Chars t.1) (x : levi q) =>
  GlobalForm.componentDensity hG a ha mu C.presentation Q t ((twistAt t) χ) *
    oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ((twistAt t) χ)) x

omit [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal] in
include hi hτ in
set_option maxHeartbeats 3600000 in
/-- A dense identity for the actual weighted weak term, with finite smooth
coefficient families of discrete series on the target Levi, gives its
pointwise expansion on the full unitary torus. -/
theorem commonLeviSmoothExpansion_of_dense {W : Type u} [Fintype W]
    (π : W → IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi q))
    (hsq : ∀ s, IsSquareIntegrableModCentralSubgroup ((Model q).splitCenter (a q))
      ((Model q).splitCenter_le_center (a q) (ha q)) (π s).obj.representation (mu q))
    (θ : W → (Chars t.1) →ₜ* (Chars q)) (hθ : ∀ s, Function.Surjective (θ s))
    (B : ∀ s, (Fin (rationalImageRank (Model q).scheme) → Circle) → CoefficientTensor (π s).obj)
    (hB : ∀ s, B s ∈ finiteSmoothFamilies _ (CoefficientTensor (π s).obj))
    {D : Set (Chars t.1)} (hD : Dense D)
    (he : ∀ χ ∈ D, ∀ x : levi q, weak χ x =
      ∑ s, (((θ s χ : levi q →ₜ* ℂˣ) x : ℂˣ) : ℂ) *
        coefficientTensorMap (π s).obj (B s ((Model q).unitaryCoordinates (θ s χ))) x) :
    ∃ (n : ℕ) (θ' : Fin n → (Chars t.1) →ₜ* (Chars q)) (φ : Fin n → (Chars q) → ℂ)
      (π' : Fin n → IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi q))
      (c : ∀ k, CoefficientTensor (π' k).obj),
      (∀ k, Function.Surjective (θ' k)) ∧
      (∀ k, IsSmoothFiniteTorusFunction (φ k ∘ (Model q).unitaryCoordinates.symm)) ∧
      (∀ k, IsSquareIntegrableModCentralSubgroup ((Model q).splitCenter (a q))
        ((Model q).splitCenter_le_center (a q) (ha q)) (π' k).obj.representation (mu q)) ∧
      ∀ χ x, weak χ x = ∑ k, φ k (θ' k χ) * (((θ' k χ : levi q →ₜ* ℂˣ) x : ℂˣ) : ℂ) *
        coefficientTensorMap (π' k).obj (c k) x := by
  have hω : Continuous (twistAt t) := continuous_discreteSeriesOrbitMap _ _ _ _ _
  let σ := base a ha mu t
  let M := chosenLeviModel t.1
  have hμ : Continuous (GlobalForm.componentDensity hG a ha mu C.presentation Q t) :=
    SourceForm.continuous_orbitDensity hG M (C.presentation t.1) σ (M.splitCenter (a t.1))
      (M.splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
      (orbitRepresentative_isSquareIntegrable M (a t.1) (ha t.1) (mu t.1) t.2) (Q t)
  have hweak (x : levi q) : Continuous (fun χ => weak χ x) :=
    (hμ.comp hω).mul ((continuous_oppositeWeakConstantTerm C hi τ hτ t q Y x).comp hω)
  obtain ⟨n, w, φ, c, hφ, h⟩ := exists_smoothCoefficientExpansion_of_dense (Model q).normCharacters
    (Model q).unitaryCoordinates (fun s => (π s).obj) θ B hB hD weak hweak he
  exact ⟨n, θ ∘ w, φ, π ∘ w, c, fun k => hθ (w k), hφ, fun k => hsq (w k), h⟩

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
