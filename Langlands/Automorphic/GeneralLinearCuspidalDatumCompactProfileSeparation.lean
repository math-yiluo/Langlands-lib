import Langlands.Analysis.CompactSubgroupAverageDuality
import Langlands.Automorphic.CuspidalAdmissible.HaarInstances
import Langlands.Automorphic.GeneralLinearCuspidalDatumProfileSeparation
import Langlands.Global.AdelicBlockCompactPolynomialDensity

/-! # Separation by height profiles and compact angular tests -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.Analysis.CompactAverage
  Langlands.Global.AdelicBlockScalarSections
  Langlands.Global.PrimitiveAdelicHeight

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

open scoped CategoryTheory.MonObj in
private theorem adelicGL_t2Space : T2Space (AdelicGL F n) := by
  let : AlgebraicGeometry.IsAffine (OperatorDeterminantSlice.matrixGroupScheme F n).X.left :=
    Langlands.GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
  exact (GeneralLinearGroupPoints.adelicHomeomorph F n).toHomeomorph.t2Space

variable [MeasurableSpace (AdelicGL F n)] [BorelSpace (AdelicGL F n)]

local notation "K" => standardCompact F n
local notation "tests" => compactPolynomialTests F n

/-- Projected height profiles and polynomial angular tests detect a continuous
coefficient on the product of the height space and the standard compact subgroup. -/
def GeneralLinearCuspidalDatumCompactProfileSeparationStatement : Prop :=
  have := ‹BorelSpace (AdelicGL F n)›;
  ∀ {m k : ℕ} (Φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin k → ℝ)), Function.Injective Φ →
    ∀ (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
      (ν : Measure K) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
      (f : EuclideanSpace ℝ (Fin m) × K → ℂ), Continuous f →
      (∀ a : C(K, ℂ), a ∈ tests → ∀ h₀ : (Fin k → ℝ) → ℂ,
        ContDiff ℝ ∞ h₀ → HasCompactSupport h₀ →
        (∫ x, conj (cuspidalDatumMellinProfile Φ h₀ x) *
          (∫ u, conj (a u) * f (x, u) ∂ν) ∂μ) = 0) →
      f = 0

theorem generalLinearCuspidalDatumCompactProfileSeparation :
    GeneralLinearCuspidalDatumCompactProfileSeparationStatement F n := by
  intro m k Φ hΦ μ _ _ ν _ _ f hf hTest
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_standardCompact F n)
  let : T2Space (AdelicGL F n) := adelicGL_t2Space F n
  let : SecondCountableTopology (AdelicGL F n) :=
    OperatorDeterminantSlice.secondCountableTopology_adelicGL F n
  let : IsLocallyFiniteMeasure ν := IsFiniteMeasure.toIsLocallyFiniteMeasure ν
  let coefficient (a : C(K, ℂ)) (x : EuclideanSpace ℝ (Fin m)) :=
    ∫ u, conj (a u) * f (x, u) ∂ν
  have hHeight (a : C(K, ℂ)) (ha : a ∈ tests) : coefficient a = 0 := by
    have hc : Continuous (coefficient a) := by
      let integrand (x : EuclideanSpace ℝ (Fin m)) (u : K) := conj (a u) * f (x, u)
      have hIntegrand : Continuous integrand.uncurry :=
        (Complex.continuous_conj.comp (a.continuous.comp continuous_snd)).mul hf
      simpa only [coefficient, Measure.restrict_univ] using
        (continuous_parametric_integral_of_continuous (μ := ν) (f := integrand)
          hIntegrand isCompact_univ)
    exact (hc.ae_eq_iff_eq μ continuous_const).mp
      (generalLinearCuspidalDatumProfileSeparation Φ hΦ μ _ hc.locallyIntegrable (hTest a ha))
  funext p
  obtain ⟨x, u⟩ := p
  let fx : C(K, ℂ) := ⟨fun v => f (x, v), hf.comp (continuous_const.prodMk continuous_id)⟩
  let pairing (a : C(K, ℂ)) := coefficient a x
  have hClosed : IsClosed {a | pairing a = 0} :=
    isClosed_eq (continuous_integral_conj_mul ν fx) continuous_const
  have hIntegrable (a : C(K, ℂ)) : Integrable (fun v => conj (a v) * fx v) ν :=
    integrable_of_continuous ν ((Complex.continuous_conj.comp a.continuous).mul fx.continuous)
  have hSpan : (Submodule.span ℂ (tests : Set C(K, ℂ)) : Set C(K, ℂ)) ⊆ {a | pairing a = 0} := by
    intro a ha
    refine Submodule.span_induction (p := fun b _ => pairing b = 0) ?_ ?_ ?_ ?_ ha
    · intro b hb
      exact congrFun (hHeight b hb) x
    · simp [pairing, coefficient]
    · intro b c _ _ hb hc
      change (∫ v, conj (b v + c v) * fx v ∂ν) = 0
      simp only [map_add, add_mul, integral_add (hIntegrable b) (hIntegrable c)]
      change pairing b + pairing c = 0
      rw [hb, hc, add_zero]
    · intro z b _ hb
      change (∫ v, conj (z * b v) * fx v ∂ν) = 0
      simp only [map_mul, mul_assoc, integral_const_mul]
      change conj z * pairing b = 0
      rw [hb, mul_zero]
  have hDensity := compactPolynomialTestDensity F n
  have hfx : pairing fx = 0 := closure_minimal hSpan hClosed (hDensity fx)
  exact eq_zero_of_integral_conj_mul_self ν fx hfx u

end Langlands.Automorphic.DiscreteHeckeIsolation
