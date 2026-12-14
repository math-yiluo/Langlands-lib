import Langlands.Covering.KazhdanPatterson.KPRankTwoSatakeCoordinate
import Langlands.Covering.KazhdanPatterson.KPSphericalContinuousLines

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.BaseChange Langlands.Correspondence Langlands.Unramified
open _root_.Polynomial

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {W I : Type} {p : W → ℕ} [∀ w, Fact (p w).Prime]

/-- A rank-two comparison with independent local spherical Hecke tests at the
outside places. The discrete coefficients include signs. In the integral term
the test acts by its Satake value on a pair with opposite varying phases. -/
def KPRankTwoSatakeLines (F : ∀ w, PadicField.{0} (p w)) (δ : W → ℂ)
    (s : I → W → Eigenvalues 2) (t : W → Eigenvalues 2) (w₀ : W) (c : I → ℂ) (b : ℂ) : Prop :=
  let H := fun w => SphericalHeckeAlgebra (F w) 1
  ∃ (χ : I → ∀ w, H w →ₐ[ℂ] ℂ) (τ : ∀ w, H w →ₐ[ℂ] ℂ)
    (L : Type) (ω α : L → W → ℝ) (z : L → ℝ → W → Fin 2 → ℂˣ)
    (ξ : L → ℝ → ∀ w, H w →ₐ[ℂ] ℂ) (d : L → ℝ → ℂ),
    (∀ i w, IsSatakeCharacter (F w) 1 (s i w) (χ i w)) ∧
    (∀ w, IsSatakeCharacter (F w) 1 (t w) (τ w)) ∧
    (∀ l r w, IsSatakeCharacter (F w) 1 (Eigenvalues.ofTuple (z l r w)) (ξ l r w)) ∧
    (∀ l r w, (z l r w 0 : ℂ) = δ w * Complex.exp (↑(ω l w * r + α l w) * Complex.I)) ∧
    (∀ l r w, (z l r w 1 : ℂ) = δ w * Complex.exp (-↑(ω l w * r + α l w) * Complex.I)) ∧
    (∀ l, ω l w₀ ≠ 0) ∧ (∀ l, Integrable (d l)) ∧ (Summable fun l => ∫ r, ‖d l r‖) ∧
    ∀ (T : Finset W) (f : ∀ w, H w),
      (∀ l, Integrable fun r => (∏ w ∈ T, ξ l r w (f w)) * d l r) ∧
      ∃ a : ℂ, HasSum (fun i => (∏ w ∈ T, χ i w (f w)) * c i) a ∧
        HasSum (fun l => ∫ r, (∏ w ∈ T, ξ l r w (f w)) * d l r)
          (a - (∏ w ∈ T, τ w (f w)) * b)

variable {F : ∀ w, PadicField.{0} (p w)} {δ : W → ℂ}
    {s : I → W → Eigenvalues 2} {t : W → Eigenvalues 2} {w₀ : W} {c : I → ℂ} {b : ℂ}

/-- Restrict spherical test identities to polynomial tests in the normalized
first Hecke element. -/
theorem KPRankTwoSatakeLines.toLineComparison (h : KPRankTwoSatakeLines F δ s t w₀ c b)
    (hδ : ∀ w, ‖δ w‖ = 1)
    (hs : ∀ i w, KPUnitarySatakeParameter (F w) (s i w))
    (ht : ∀ w, KPUnitarySatakeParameter (F w) (t w))
    (hs' : ∀ i w, standardHeckeScalar (F w) (s i w) 2 = δ w ^ 2)
    (ht' : ∀ w, standardHeckeScalar (F w) (t w) 2 = δ w ^ 2) :
    KPSphericalLineComparison (fun i w => kpRankTwoSatakeCoordinate (F w) (δ w) (s i w))
      (fun w => kpRankTwoSatakeCoordinate (F w) (δ w) (t w)) w₀ c b := by
  obtain ⟨χ, τ, L, ω, α, z, ξ, d, hχ, hτ, hξ, h₀, h₁, hω, hd, hsum, he⟩ := h
  let u := fun l r w => 1/2 + kpRankTwoSatakeAmplitude (F w) * Real.cos (ω l w * r + α l w)
  have hc : Summable c := by
    obtain ⟨a, ha, -⟩ := (he ∅ (fun _ => 1)).2
    simpa using ha.summable
  refine ⟨hc, L, u, d, ?_, ?_, ?_, hd, hsum, ?_⟩
  · intro l w
    unfold u
    fun_prop
  · intro l r w
    have hb := kpRankTwoSatakeAmplitude_bounds (F w)
    have ht := abs_le.mp (Real.abs_cos_le_one (ω l w * r + α l w))
    simp only [u, Set.mem_Icc]
    constructor <;> nlinarith [hb.1, hb.2, ht.1, ht.2]
  · intro l
    exact ⟨1/2, kpRankTwoSatakeAmplitude (F w₀), ω l w₀, α l w₀,
      (kpRankTwoSatakeAmplitude_bounds _).1.ne', hω l, fun _ => rfl⟩
  · intro T R
    let f := fun w => kpRankTwoSatakePolynomial (F w) (δ w) (R w)
    obtain ⟨a, ha, hL⟩ := (he T f).2
    have hd' (i : I) (w : W) : χ i w (f w) =
        Complex.ofReal ((R w).eval (kpRankTwoSatakeCoordinate (F w) (δ w) (s i w))) :=
      kpRankTwoSatakePolynomial_eval (hδ w) (hs i w) (hs' i w) (hχ i w) _
    have hb' (w : W) : τ w (f w) =
        Complex.ofReal ((R w).eval (kpRankTwoSatakeCoordinate (F w) (δ w) (t w))) :=
      kpRankTwoSatakePolynomial_eval (hδ w) (ht w) (ht' w) (hτ w) _
    have hu (l : L) (r : ℝ) (w : W) : ξ l r w (f w) = Complex.ofReal ((R w).eval (u l r w)) :=
      kpRankTwoSatakePolynomial_cos (hδ w) (z l r w) _ (h₀ l r w) (h₁ l r w) (hξ l r w) _
    rw [← ha.tsum_eq] at hL
    simpa only [hd', hb', hu, Complex.real_smul, Complex.ofReal_prod] using hL

end Langlands.KazhdanPatterson
