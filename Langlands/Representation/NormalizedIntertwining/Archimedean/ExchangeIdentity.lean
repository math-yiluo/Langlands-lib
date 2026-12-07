import Langlands.Representation.NormalizedIntertwining.Archimedean.RightDerivativeCalculus
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviConjugationMeasure
import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics

/-!
# Derivatives along the compact block Levi under the intertwining integral

For a smooth function `f` on `GL_N(F)` whose intertwining integral
`T f(h) = ∫_x f(w_σ⁻¹ n(x) h) dx` is smooth, and whose block Levi majorants have integrable
intertwining integrands, the integral over `N_σ` of `R(D)(R(w_σ⁻¹ n(x) g) f)(y)` at a point `y` of
the compact block Levi equals `R(w_σ D w_σ⁻¹)(R(g) T f)(w_σ y w_σ⁻¹)`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal Topology
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F] {N : ℕ}

/-- The archimedean inversion radical is continuous in its coordinates. -/
theorem continuous_inversionRadical (B : BlockShape N) (σ : Equiv.Perm (Fin B.length)) :
    Continuous (inversionRadical F B σ) := by
  have h : ∀ x : InversionCoordinates B σ → F, inversionRadical F B σ x =
      ((inversionCoordinates (B.blockPermutation σ⁻¹)).symm
        (x ∘ (Unnormalized.inversionCoordinatesEquiv B σ).symm)).val := by
    intro x
    rw [← inversionRadical_eq_inversionCoordinates_symm]
    congr 1
    funext c
    simp
  rw [funext h]
  exact continuous_subtype_val.comp ((inversionCoordinates _).symm.continuous.comp
    (continuous_pi fun r => continuous_apply _))

/-- Conjugating an exponential curve conjugates its direction. -/
theorem conj_expCurve (w : Langlands.GeneralLinear N F) (X : Matrix (Fin N) (Fin N) F) (t : ℝ) :
    w * expCurve F X t * w⁻¹ =
      expCurve F ((w : Matrix (Fin N) (Fin N) F) * X *
        ((w⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F)) t := by
  apply Units.ext
  simp only [Units.val_mul, coe_expCurve]
  rw [← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_units_conj]

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- The exchange identity for one word. Let `f` be smooth with smooth intertwining integral
`T f(h) = ∫_x f(w⁻¹ n(x) h) dx`, and suppose the block Levi majorants of `f` along words of length
at most `L` in the directions of `K_M` have integrable intertwining integrands. Then for every such
word `D`, every `g` and every `y ∈ K_M`,
`∫_x R(D)(R(w⁻¹ n(x) g) f)(y) dx = R(w D w⁻¹)(R(g) T f)(w y w⁻¹)`. -/
theorem integral_iteratedRightDerivative_rightTranslation (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hT : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun h => ∫ x,
      f ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * h) ∂(Measure.pi fun _ => μ)))
    {L : ℕ} (hint : ∀ D' : List (Matrix (Fin N) (Fin N) F),
      (∀ X ∈ D', X ∈ compactLeviDirections B) → D'.length ≤ L → ∀ g,
        Integrable (fun x => leviSupMajorant F B D' f
          ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
          (Measure.pi fun _ => μ)) :
    ∀ D : List (Matrix (Fin N) (Fin N) F), (∀ X ∈ D, X ∈ compactLeviDirections B) →
      D.length ≤ L → ∀ (g : Langlands.GeneralLinear N F) {y : Langlands.GeneralLinear N F},
      y ∈ compactLevi F B →
      ∫ x, iteratedRightDerivative F D (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
          ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g) f) y
          ∂(Measure.pi fun _ => μ) =
        iteratedRightDerivative F (D.map fun X =>
            ((weylRepresentative F B σ : Langlands.GeneralLinear N F) :
              Matrix (Fin N) (Fin N) F) * X *
            (((weylRepresentative F B σ)⁻¹ : Langlands.GeneralLinear N F) :
              Matrix (Fin N) (Fin N) F))
          (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g (fun h => ∫ x,
            f ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * h)
            ∂(Measure.pi fun _ => μ)))
          (weylRepresentative F B σ * y * (weylRepresentative F B σ)⁻¹) := by
  set w := weylRepresentative F B σ with hw
  set ν := Measure.pi fun _ : InversionCoordinates B σ => μ with hν
  set T : Langlands.GeneralLinear N F → ℂ :=
    fun h => ∫ x, f (w⁻¹ * inversionRadical F B σ x * h) ∂ν with hTdef
  have hcn : ∀ g : Langlands.GeneralLinear N F,
      Continuous fun x : InversionCoordinates B σ → F => w⁻¹ * inversionRadical F B σ x * g :=
    fun g => (continuous_const.mul (continuous_inversionRadical B σ)).mul continuous_const
  have hψ : ∀ h : Langlands.GeneralLinear N F, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) h f) :=
    fun h => hf.comp contMDiff_mul_right
  intro D
  induction D with
  | nil =>
    intro _ _ g y hy
    change ∫ x, f (y * (w⁻¹ * inversionRadical F B σ x * g)) ∂ν = T (w * y * w⁻¹ * g)
    have h1 := integral_compactLevi_mul B σ μ hy f g
    simp only [hTdef, mul_assoc] at h1 ⊢
    exact h1
  | cons X D₀ ih =>
    intro hD hL g y hy
    have hX : X ∈ compactLeviDirections B := hD X List.mem_cons_self
    have hD₀ : ∀ Z ∈ D₀, Z ∈ compactLeviDirections B :=
      fun Z hZ => hD Z (List.mem_cons_of_mem _ hZ)
    have hL₀ : D₀.length ≤ L := le_trans (by simp) hL
    set X' : Matrix (Fin N) (Fin N) F := (w : Matrix (Fin N) (Fin N) F) * X *
      ((w⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) with hX'
    set Φ := iteratedRightDerivative F (D₀.map fun Z =>
        (w : Matrix (Fin N) (Fin N) F) * Z *
          ((w⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F))
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g T) with hΦ
    have hTsm : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ T := hT
    have hΦsm : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ Φ :=
      contMDiff_iteratedRightDerivative (hTsm.comp contMDiff_mul_right) _
    -- the integrals along the curve `t ↦ y exp(tX)`
    have hcurve : ∀ t : ℝ, ∫ x, iteratedRightDerivative F D₀
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
          (w⁻¹ * inversionRadical F B σ x * g) f) (y * expCurve F X t) ∂ν =
        Φ (w * y * w⁻¹ * expCurve F X' t) := by
      intro t
      rw [ih hD₀ hL₀ g (mul_expCurve_mem_compactLevi B hy hX t)]
      congr 1
      rw [← conj_expCurve]
      group
    -- differentiation under the integral sign
    have hDUI := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := (0 : ℝ))
      (F := fun t x => iteratedRightDerivative F D₀
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
          (w⁻¹ * inversionRadical F B σ x * g) f) (y * expCurve F X t))
      (F' := fun t x => iteratedRightDerivative F (X :: D₀)
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
          (w⁻¹ * inversionRadical F B σ x * g) f) (y * expCurve F X t))
      (bound := fun x => leviSupMajorant F B (X :: D₀) f (w⁻¹ * inversionRadical F B σ x * g))
      Filter.univ_mem
      (Filter.Eventually.of_forall fun t =>
        ((continuous_iteratedRightDerivative_rightTranslation hf D₀).comp
          ((hcn g).prodMk continuous_const)).aestronglyMeasurable)
      ((hint D₀ hD₀ hL₀ g).mono'
        ((continuous_iteratedRightDerivative_rightTranslation hf D₀).comp
          ((hcn g).prodMk continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x =>
          norm_le_leviSupMajorant B D₀ hf _ (mul_expCurve_mem_compactLevi B hy hX 0)))
      ((continuous_iteratedRightDerivative_rightTranslation hf (X :: D₀)).comp
          ((hcn g).prodMk continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x t _ =>
        norm_le_leviSupMajorant B (X :: D₀) hf _ (mul_expCurve_mem_compactLevi B hy hX t))
      (hint (X :: D₀) hD hL g)
      (Filter.Eventually.of_forall fun x t _ =>
        hasDerivAt_apply_mul_expCurve (contMDiff_iteratedRightDerivative (hψ _) D₀) y X t)
    have h2 := hDUI.2
    simp only [hcurve, expCurve_zero, mul_one] at h2
    have h3 := hasDerivAt_apply_mul_expCurve hΦsm (w * y * w⁻¹) X' 0
    rw [expCurve_zero, mul_one] at h3
    exact h2.unique h3

end Langlands.NormalizedIntertwining.Archimedean
