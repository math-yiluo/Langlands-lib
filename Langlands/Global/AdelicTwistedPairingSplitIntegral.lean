import Langlands.Global.AdelicNestedSplitDensity
import Langlands.Global.AdelicRelativeCorootHaar
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Exponential integrals over the relative split component

For a standard parabolic subgroup `P` of a standard parabolic family, the relative positive split
component `B ≅ A_P ∩ G(𝔸)¹` carries the coroot coordinates `relativeSplitCoordinatesEquiv`
`B ≃ ℝ^{Δ_P}`. This module shows that the integral against `δ_P(b)^{-1} db` of a function which,
in these coordinates, vanishes outside a translated positive orthant `{x : x_α > c_α}` and is
bounded there by `C exp(∑ (s_α x_α + k_α |x_α|))` is finite as soon as the exponents `s_α` are
negative enough (`lintegral_relativePositive_lt_top`). This is the integral over `A_Q` in the
convergence of Lapid's twisted integrals (Lapid 2011, §5.2, p.320). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global

/-- For `t > c`, `|t| ≤ t + 2|c|`. -/
theorem abs_le_add_two_abs_of_lt {t c : ℝ} (h : c < t) : |t| ≤ t + 2 * |c| := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    linarith [abs_nonneg c]
  · rw [abs_of_neg ht]
    linarith [neg_le_abs c]

/-- On `ℝ^Idx`, the product of the functions `x_i ↦ 1_{x_i > c_i} e^{t_i x_i}` is integrable when
every `t_i` is negative. -/
theorem integrable_orthant_exp {Idx : Type*} [Fintype Idx] (t c : Idx → ℝ) (ht : ∀ i, t i < 0) :
    Integrable (fun x : Idx → ℝ =>
      ∏ i, (Ioi (c i)).indicator (fun u => Real.exp (t i * u)) (x i)) := by
  have h := Integrable.fintype_prod
    (f := fun i u => (Ioi (c i)).indicator (fun u => Real.exp (t i * u)) u)
    fun i => (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi (ht i) (c i))
  rw [← volume_pi] at h
  exact h

/-- **Exponential integrals over a translated orthant.** For `t_i < 0`,
`∫_{x_i > c_i} e^{∑ t_i x_i} dx < ∞` on `ℝ^Idx`. -/
theorem lintegral_orthant_exp_lt_top {Idx : Type*} [Fintype Idx] (t c : Idx → ℝ) (ht : ∀ i, t i < 0) :
    ∫⁻ x : Idx → ℝ, {x : Idx → ℝ | ∀ i, c i < x i}.indicator
      (fun x => ENNReal.ofReal (Real.exp (∑ i, t i * x i))) x < ∞ := by
  have h := (integrable_orthant_exp t c ht).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => Finset.prod_nonneg fun i _ =>
    indicator_nonneg (fun u _ => (Real.exp_pos _).le) _)] at h
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) h
  by_cases hx : ∀ i, c i < x i
  · rw [indicator_of_mem (show x ∈ {x : Idx → ℝ | ∀ i, c i < x i} from hx)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_sum]
    refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    rw [indicator_of_mem (show x i ∈ Ioi (c i) from hx i)]
  · rw [indicator_of_notMem (show x ∉ {x : Idx → ℝ | ∀ i, c i < x i} from hx)]
    exact zero_le

/-- **Exponential integrals over a translated orthant, with absolute values.** For `k_i ≥ 0` and
`s_i + k_i < 0`, `∫_{x_i > c_i} e^{∑ (s_i x_i + k_i |x_i|)} dx < ∞` on `ℝ^Idx`: on the orthant
`|x_i| ≤ x_i + 2|c_i|`. -/
theorem lintegral_orthant_exp_abs_lt_top {Idx : Type*} [Fintype Idx] (s c k : Idx → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hs : ∀ i, s i + k i < 0) :
    ∫⁻ x : Idx → ℝ, {x : Idx → ℝ | ∀ i, c i < x i}.indicator
      (fun x => ENNReal.ofReal (Real.exp (∑ i, (s i * x i + k i * |x i|)))) x < ∞ := by
  set A : ℝ := ∑ i, 2 * k i * |c i|
  have hpt : ∀ x : Idx → ℝ, {x : Idx → ℝ | ∀ i, c i < x i}.indicator
      (fun x => ENNReal.ofReal (Real.exp (∑ i, (s i * x i + k i * |x i|)))) x ≤
      ENNReal.ofReal (Real.exp A) * {x : Idx → ℝ | ∀ i, c i < x i}.indicator
        (fun x => ENNReal.ofReal (Real.exp (∑ i, (s i + k i) * x i))) x := by
    intro x
    by_cases hx : ∀ i, c i < x i
    · rw [indicator_of_mem (show x ∈ {x : Idx → ℝ | ∀ i, c i < x i} from hx),
        indicator_of_mem (show x ∈ {x : Idx → ℝ | ∀ i, c i < x i} from hx),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_exp, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := abs_le_add_two_abs_of_lt (hx i)
      have h2 := mul_le_mul_of_nonneg_left h1 (hk i)
      linarith
    · rw [indicator_of_notMem (show x ∉ {x : Idx → ℝ | ∀ i, c i < x i} from hx)]
      exact zero_le
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_orthant_exp_lt_top (fun i => s i + k i) c hs)

end Langlands.Global

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus AdelicGroupPoints.ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

/-- The coefficient `d_α = Re ⟨−2ρ_P, α̌_P⟩` of the inverse modulus `δ_P^{-1}` in the coroot
coordinate `x_α` of the relative split component (`relativeSplitCoordinateDensity_eq`). -/
def relativeSplitDensityCoefficient (α : fam.relativeSimpleRoots J) : ℝ :=
  (fam.corootValue J (-modulusParameter F (fam.P J)) α).re

/-- **The modular density in coroot coordinates.** At the relative split point with coroot
coordinates `x`, the density `δ_P^{-1}` is `exp (∑_α x_α d_α)`. -/
theorem relativeSplitCoordinateDensity_eq (x : fam.relativeSimpleRoots J → ℝ) :
    fam.relativeSplitCoordinateDensity J x =
      ENNReal.ofReal (Real.exp (∑ α, x α * fam.relativeSplitDensityCoefficient J α)) := by
  unfold relativeSplitCoordinateDensity relativePositiveDensity inverseModulus parameterPower
  congr 1
  rw [Complex.norm_exp]
  congr 1
  have h := ((fam.relativeCorootHaar J).choose_spec.1
    ((fam.relativeSplitCoordinatesEquiv J).symm x)).2
  have hx : ((fam.relativeCorootHaar J).choose
      ((fam.relativeSplitCoordinatesEquiv J).symm x)).toAdd = x :=
    (fam.relativeSplitCoordinatesEquiv J).apply_symm_apply x
  rw [hx] at h
  rw [h, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, Complex.real_smul, Complex.re_ofReal_mul]
  rfl

/-- **Finiteness of exponential integrals over the relative split component.** Let `da` be a Haar
measure on the relative positive split component `B` of `P` and `Φ ≥ 0` a function on `B` which,
in the coroot coordinates `x = x(b)`, vanishes unless `x_α > c_α` for all `α ∈ Δ_P` and is at most
`C exp (∑_α (s_α x_α + k_α |x_α|))` there. If `k_α ≥ 0` and `s_α + k_α + |d_α| < 0` for the
coefficients `d_α` of the modular density, then `∫_B Φ(b) δ_P(b)^{-1} db < ∞`. -/
theorem lintegral_relativePositive_lt_top
    (da : Measure (relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)))
    (hda : da.IsHaarMeasure)
    (Φ : relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J) → ℝ≥0∞)
    (s c k : fam.relativeSimpleRoots J → ℝ) (C : ℝ) (hk : ∀ α, 0 ≤ k α)
    (hs : ∀ α, s α + k α + |fam.relativeSplitDensityCoefficient J α| < 0)
    (hΦ : ∀ b, Φ b ≤ {x : fam.relativeSimpleRoots J → ℝ | ∀ α, c α < x α}.indicator
      (fun x => ENNReal.ofReal (C * Real.exp (∑ α, (s α * x α + k α * |x α|))))
      (fam.relativeSplitCoordinatesEquiv J b)) :
    ∫⁻ b, Φ b * relativePositiveDensity (fam.p J) (fam.l J) (fam.a J) b ∂da < ∞ := by
  obtain ⟨c', -, hp⟩ := fam.exists_measurePreserving_relativeSplitCoordinatesEquiv J da hda
  have htr : ∫⁻ b, Φ b * relativePositiveDensity (fam.p J) (fam.l J) (fam.a J) b ∂da =
      ∫⁻ x, Φ ((fam.relativeSplitCoordinatesEquiv J).symm x) *
        fam.relativeSplitCoordinateDensity J x ∂(c' • (volume : Measure _)) := by
    rw [← hp.lintegral_comp_emb
      (fam.relativeSplitCoordinatesEquiv J).symm.toMeasurableEquiv.measurableEmbedding]
    rfl
  rw [htr, lintegral_smul_measure]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
  set d := fam.relativeSplitDensityCoefficient J
  set S : Set (fam.relativeSimpleRoots J → ℝ) := {x | ∀ α, c α < x α}
  have hbound : ∀ x, Φ ((fam.relativeSplitCoordinatesEquiv J).symm x) *
      fam.relativeSplitCoordinateDensity J x ≤
      ENNReal.ofReal (max C 0) * S.indicator
        (fun x => ENNReal.ofReal (Real.exp (∑ α, (s α * x α + (k α + |d α|) * |x α|)))) x := by
    intro x
    have h1 := hΦ ((fam.relativeSplitCoordinatesEquiv J).symm x)
    rw [Homeomorph.apply_symm_apply] at h1
    rw [fam.relativeSplitCoordinateDensity_eq J x]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx] at h1 ⊢
      calc Φ ((fam.relativeSplitCoordinatesEquiv J).symm x) *
            ENNReal.ofReal (Real.exp (∑ α, x α * d α))
          ≤ ENNReal.ofReal (max C 0 * Real.exp (∑ α, (s α * x α + k α * |x α|))) *
            ENNReal.ofReal (Real.exp (∑ α, x α * d α)) := by
            refine mul_le_mul_left (h1.trans (ENNReal.ofReal_le_ofReal ?_)) _
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ = ENNReal.ofReal (max C 0) * ENNReal.ofReal
            (Real.exp (∑ α, (s α * x α + k α * |x α|)) * Real.exp (∑ α, x α * d α)) := by
            rw [ENNReal.ofReal_mul (le_max_right _ _), mul_assoc,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        _ ≤ ENNReal.ofReal (max C 0) * ENNReal.ofReal
            (Real.exp (∑ α, (s α * x α + (k α + |d α|) * |x α|))) := by
            refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
            rw [← Real.exp_add, Real.exp_le_exp, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun α _ => ?_
            have h2 := le_abs_self (x α * d α)
            rw [abs_mul] at h2
            linarith
    · rw [indicator_of_notMem hx] at h1 ⊢
      rw [nonpos_iff_eq_zero.mp h1, zero_mul]
      exact zero_le
  refine lt_of_le_of_lt (lintegral_mono hbound) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_orthant_exp_abs_lt_top s c (fun α => k α + |d α|)
      (fun α => add_nonneg (hk α) (abs_nonneg _)) fun α => by linarith [hs α])

end Langlands.Global.StandardParabolicFamily
