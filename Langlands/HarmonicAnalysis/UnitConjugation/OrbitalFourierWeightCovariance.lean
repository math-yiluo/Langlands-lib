import Langlands.HarmonicAnalysis.Distribution.WeightedDensity
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitalMeasure
import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalVanishingTransport
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierStabilityFromDensity
import Langlands.HarmonicAnalysis.UnitConjugation.SliceDiscriminantFactor
import Langlands.Group.GL.LocalFieldTopology

/-! # Central translation and conjugation of the weighted orbital Fourier density -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function MeasureTheory Module QuotientIntegration Set _root_.Topology
open Hecke.TestFunction (pullback)
open LinearHaarScaling.Internal (absE)

universe u v

section Density

variable {A : Type v} [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A]
  [TotallyDisconnectedSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

private theorem ae_density_comp_of_test_pullback {μ : Measure A} (e : A ≃ₜ A)
    (he : MeasurePreserving e μ μ) {θ : A → ℂ} (hθ : LocallyIntegrable θ μ) (c : ℂ)
    (h : ∀ f : SchwartzBruhat A, (∫ y, θ y * pullback e.symm f y ∂μ) = c * ∫ y, θ y * f y ∂μ) :
    θ ∘ e =ᵐ[μ] fun y => c * θ y := by
  have hLoc : LocallyIntegrable (θ ∘ e) μ := (locallyIntegrable_map_homeomorph e).mp (he.map_eq.symm ▸ hθ)
  have hc : LocallyIntegrable (fun y => c * θ y) μ := hθ.smul c
  have hEq := Distribution.ae_eq_of_density_eq_on_open isOpen_univ hLoc hc (fun f _ => by
    calc
      (∫ y, (θ ∘ e) y * f y ∂μ) = ∫ y, θ (e y) * pullback e.symm f (e y) ∂μ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro y
        change θ (e y) * f y = θ (e y) * f (e.symm (e y))
        rw [e.symm_apply_apply]
      _ = ∫ y, θ y * pullback e.symm f y ∂μ :=
        he.integral_comp e.measurableEmbedding (fun y => θ y * pullback e.symm f y)
      _ = c * ∫ y, θ y * f y ∂μ := h f
      _ = ∫ y, c * θ y * f y ∂μ := by simp only [mul_assoc, integral_const_mul])
  simpa only [Measure.restrict_univ] using hEq

end Density

section Orbital

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

local notation "wη" => adjointEtaWeight F

variable {F}

omit [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem pairingFourierSB_translate (ψ : UnitaryAdditiveCharacter F)
    {B : LinearMap.BilinForm F A} (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
    (z y : A) (f : SchwartzBruhat A) :
    pairingFourierSB ψ hB.isSymm hB.nondegenerate μ (translateTest (-z) f) y =
      ψ.complex (B y z) * pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f y := by
  let e := Homeomorph.addRight z
  have he : MeasurePreserving e μ.measure μ.measure := measurePreserving_add_right μ.measure z
  rw [pairingFourierSB_apply, pairingFourierSB_apply, ← integral_const_mul]
  rw [← he.integral_comp e.measurableEmbedding
    (fun t => (ψ (B y t) : ℂ) * translateTest (-z) f t)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  change ψ.complex (B y (t + z)) * f (t + z + -z) =
    ψ.complex (B y z) * (ψ.complex (B y t) * f t)
  rw [add_neg_cancel_right, map_add, AddChar.map_add_eq_mul]
  ac_rfl

variable (x : A) [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
  [BorelSpace (LeftQuotient (conjugationCentralizer x))]
  (ν : Measure (LeftQuotient (conjugationCentralizer x))) (hconv : OrbitalIntegralConverges x ν)

/-- The norm of an orbital Fourier density after weighting by the
absolute discriminant is invariant almost everywhere under each conjugation
and each central translation. -/
def OrbitalFourierWeightCovarianceStatement (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
    (μG : Measure Aˣ) (μH : Measure (conjugationCentralizer x)) [μH.IsMulRightInvariant]
    (θ : A → ℂ) : Prop :=
  have := ‹BorelSpace Aˣ›
  have := ‹BorelSpace (LeftQuotient (conjugationCentralizer x))›
  IsCompatible (conjugationCentralizer x) μG μH ν → LocallyIntegrable θ μ.measure →
  (∀ f : SchwartzBruhat A, distributionFourier ψ hB.isSymm hB.nondegenerate μ
    (orbitalDistribution x ν hconv) f = ∫ y, θ y * f y ∂μ.measure) →
  (∀ g : Aˣ, ∀ᵐ y ∂μ.measure,
    ‖θ (conjugationHomeomorph g y)‖ * wη (conjugationHomeomorph g y) = ‖θ y‖ * wη y) ∧
  (∀ z ∈ Subalgebra.center F A, ∀ᵐ y ∂μ.measure,
    ‖θ (y + z)‖ * wη (y + z) = ‖θ y‖ * wη y)

set_option maxHeartbeats 850000 in
theorem orbitalFourierWeightCovariance (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A)
    (μG : Measure Aˣ) (μH : Measure (conjugationCentralizer x)) [μH.IsMulRightInvariant]
    (θ : A → ℂ) : OrbitalFourierWeightCovarianceStatement x ν hconv ψ B hB μ μG μH θ := by
  intro hν hθ hD
  have : T2Space F := LocalFieldTopology.t2Space F
  have : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  have : T2Space A := t2Space_of_finiteDimensional F A
  have : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have : TotallyDisconnectedSpace A :=
    (finiteDimensionalCoordinates F A).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let D := distributionFourier ψ hB.isSymm hB.nondegenerate μ (orbitalDistribution x ν hconv)
  have hinv := distributionFourier_isConjugationInvariant ψ hB μ
    (orbitalDistribution_mem_invariantSupportedIn_of_isCompatible x μG μH ν hν hconv).1
  constructor
  · intro g
    let e := conjugationHomeomorph g
    have he := pairingHaarPreservation B μ.measure hB g
    have hes : e.symm = conjugationHomeomorph g⁻¹ :=
      Homeomorph.ext (conjugationHomeomorph_symm g)
    have h := ae_density_comp_of_test_pullback e he hθ 1 (fun f => by
      rw [hes, ← hD, ← hD, one_mul]
      exact (isConjugationInvariant_iff D).mp hinv g⁻¹ f)
    filter_upwards [h] with y hy
    change θ (conjugationHomeomorph g y) = 1 * θ y at hy
    rw [hy, one_mul]
    simp only [adjointEtaWeight, conjugationHomeomorph_apply, adjointEta_conj]
  · intro z hz
    let e := Homeomorph.addRight z
    let c := ψ.complex (B x z)
    have he : MeasurePreserving e μ.measure μ.measure := measurePreserving_add_right μ.measure z
    have hcZ (q : LeftQuotient (conjugationCentralizer x)) : B (orbitalPoint x q) z = B x z := by
      induction q using Quotient.inductionOn with
      | h g =>
        change B (((g⁻¹ : Aˣ) : A) * x * (g : A)) z = B x z
        have hz' : (((g⁻¹ : Aˣ) : A) * z * (g : A)) = z := by
          rw [mul_assoc, ← (Subalgebra.mem_center_iff.mp hz) (g : A),
            ← mul_assoc, Units.inv_mul, one_mul]
        simpa only [inv_inv, hz'] using hB.conj_invariant g⁻¹ x z
    have hTranslate (f : SchwartzBruhat A) : D (translateTest (-z) f) = c * D f := by
      simp only [D, distributionFourier_apply, orbitalDistribution_apply, orbitalIntegrand_eq_comp_orbitalPoint]
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro q
      change pairingFourierSB ψ hB.isSymm hB.nondegenerate μ (translateTest (-z) f) (orbitalPoint x q) = _
      rw [pairingFourierSB_translate ψ hB μ, hcZ]
      rfl
    have h : θ ∘ e =ᵐ[μ.measure] fun a => c * θ a :=
      ae_density_comp_of_test_pullback e he hθ c (fun f => by
        rw [← hD, ← hD]
        exact hTranslate f)
    filter_upwards [h] with y hy
    change θ (y + z) = c * θ y at hy
    rw [hy, norm_mul, show ‖c‖ = 1 from ψ.norm_complex _, one_mul]
    have hη : adjointEta F (y + z) = adjointEta F y := by
      unfold adjointEta
      rw [adjointEndomorphism_add_central (F := F) (Subalgebra.mem_center_iff.mp hz)]
    rw [adjointEtaWeight, adjointEtaWeight, hη]

end Orbital

end Langlands.HarmonicAnalysis.UnitConjugation
