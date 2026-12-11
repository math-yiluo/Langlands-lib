import Langlands.Representation.Archimedean.CoverInducedSectionGrowth
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Integrating Schwartz tests against normalized sections -/

noncomputable section

namespace Langlands.Archimedean

open Function Filter Langlands.RealReductive MeasureTheory Multiplicative Set
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (P : ParabolicPair R)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  (τ : P.coverM p →* (W →L[ℂ] W)) {ν : P.ComplexDual}
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (μ : Measure E)

local notation "γ" => R.coverOneParameter p
local notation "scale" => coverAlgebraicScale R p

variable (f : CoverSchwartzSpace R p μ)

omit [IsTopologicalGroup E] [CompleteSpace W] [BorelSpace E] [SecondCountableTopology E] in
/-- A polynomial bound gives a common majorant at translate points with
bounded algebraic scale. -/
theorem norm_coverSchwartzOrbit_le_of_growth {u : E → W} {C : ℝ} (m : ℕ) (hC : 0 ≤ C)
    (hu : ∀ g, ‖u g‖ ≤ C * scale g ^ m)
    (g x : E) {B : ℝ} (hx : scale x ≤ B) :
    ‖f.val g • u (g⁻¹ * x)‖ ≤ (C * B ^ m) * (scale g ^ m * ‖f.val g‖) := by
  have hg : 0 ≤ scale g := zero_le_one.trans (one_le_coverAlgebraicScale R p g)
  have hscale : scale (g⁻¹ * x) ≤ scale g * B := by
    calc
      _ ≤ scale g⁻¹ * scale x := coverAlgebraicScale_mul_le R p _ _
      _ ≤ _ := by
        rw [coverAlgebraicScale_inv]
        exact mul_le_mul_of_nonneg_left hx hg
  have hpow := pow_le_pow_left₀ (zero_le_one.trans (one_le_coverAlgebraicScale R p (g⁻¹ * x)))
    hscale m
  rw [norm_smul]
  calc
    _ ≤ ‖f.val g‖ * (C * scale (g⁻¹ * x) ^ m) :=
      mul_le_mul_of_nonneg_left (hu (g⁻¹ * x)) (norm_nonneg _)
    _ ≤ ‖f.val g‖ * (C * (scale g * B) ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC) (norm_nonneg _)
    _ = _ := by rw [mul_pow]; ring

omit [CompleteSpace W] [BorelSpace E] [SecondCountableTopology E] in
private theorem continuous_schwartzOrbit {u : E → W} (hu : Continuous u) (x : E) :
    Continuous (fun g : E => f.val g • u (g⁻¹ * x)) :=
  (ParabolicPair.continuous_coverSchwartzValue p μ f).smul
    (hu.comp (continuous_inv.mul continuous_const))

omit [CompleteSpace W] in
private theorem integrable_schwartzOrbit_of_growth {u : E → W} (hu : Continuous u)
    {C : ℝ} (m : ℕ) (hC : 0 ≤ C) (hGrowth : ∀ g, ‖u g‖ ≤ C * scale g ^ m) (x : E) :
    Integrable (fun g : E => f.val g • u (g⁻¹ * x)) μ := by
  have hInt := (ParabolicPair.coverSchwartzWeightedNorm_integrable_and_eq p μ f m).1
  exact (hInt.const_mul (C * scale x ^ m)).mono'
    (continuous_schwartzOrbit p μ f hu x).aestronglyMeasurable
    (Eventually.of_forall fun g => norm_coverSchwartzOrbit_le_of_growth p μ f m hC hGrowth g x le_rfl)

variable (F : P.inducedSmooth p τ ν)

local notation "D" => fun w => iteratedRightDerivative (R.coverOneParameter p) w F.val

omit [CompleteSpace W] in
/-- Polynomial growth of a right word makes its orbit against a Schwartz
test integrable at every point of the cover. -/
theorem integrable_coverInducedSchwartzRightWord
    (hF : HasCoverInducedSectionDerivativeGrowth p P τ F)
    (w : List ↥R.lieAlgebra) (x : E) :
    Integrable (fun g : E => f.val g • (D) w (g⁻¹ * x)) μ := by
  obtain ⟨C, hC, m, hb⟩ := hF w
  exact integrable_schwartzOrbit_of_growth p μ f ((sectionRightWord_spec p P τ F).1 w) m hC hb x

variable (hp : IsFiniteCentralCover p)

include hp in
omit [CompleteSpace W] in
private theorem continuous_integral_schwartzRightWord
    (hF : HasCoverInducedSectionDerivativeGrowth p P τ F) (w : List ↥R.lieAlgebra) :
    Continuous (fun x : E => ∫ g : E, f.val g • (D) w (g⁻¹ * x) ∂μ) := by
  obtain ⟨C, hC, m, hb⟩ := hF w
  have hD := (sectionRightWord_spec p P τ F).1 w
  apply continuous_iff_continuousAt.mpr
  intro x
  let B := scale x + 1
  have hloc : ∀ᶠ y in 𝓝 x, scale y < B :=
    (R.continuous_coverAlgebraicScale p hp).continuousAt.eventually_lt continuousAt_const
      (lt_add_one _)
  refine continuousAt_of_dominated (bound := fun g => (C * B ^ m) * (scale g ^ m * ‖f.val g‖))
    (Eventually.of_forall fun y => (continuous_schwartzOrbit p μ f hD y).aestronglyMeasurable)
    (hloc.mono fun y hy => Eventually.of_forall fun g =>
      norm_coverSchwartzOrbit_le_of_growth p μ f m hC hb g y hy.le)
    ((ParabolicPair.coverSchwartzWeightedNorm_integrable_and_eq p μ f m).1.const_mul _)
    (Eventually.of_forall fun g => ?_)
  exact (hD.comp (continuous_const.mul continuous_id)).continuousAt.const_smul _

omit [IsTopologicalGroup E] [CompleteSpace W] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
private theorem hasDerivAt_sectionRightWord_curve
    (X : R.lieAlgebra) (w : List ↥R.lieAlgebra) (g : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (D) w (g * γ X (ofAdd s))) ((D) (X :: w) (g * γ X (ofAdd t))) t := by
  have hd := (sectionRightWord_spec p P τ F).2 X w (g * γ X (ofAdd t))
  rw [← sub_self t] at hd
  have he (s : ℝ) : (g * γ X (ofAdd t)) * γ X (ofAdd (s - t)) = g * γ X (ofAdd s) := by
    rw [mul_assoc, ← map_mul]
    change g * γ X (ofAdd (t + (s - t))) = _
    rw [add_comm t, sub_add_cancel]
  simpa only [comp_def, he] using hd.comp_sub_const t t

include hp in
omit [CompleteSpace W] in
private theorem hasDerivAt_integral_schwartzRightWord
    (hF : HasCoverInducedSectionDerivativeGrowth p P τ F)
    (X : R.lieAlgebra) (w : List ↥R.lieAlgebra) (x : E) :
    HasDerivAt (fun t : ℝ => ∫ g : E, f.val g • (D) w (g⁻¹ * (x * γ X (ofAdd t))) ∂μ)
      (∫ g : E, f.val g • (D) (X :: w) (g⁻¹ * x) ∂μ) 0 := by
  let c (t : ℝ) := x * γ X (ofAdd t)
  have hc : Continuous c := by
    have h := (R.continuous_coverExp p hp).comp
      ((continuous_id : Continuous (id : ℝ → ℝ)).smul (continuous_const (y := X)))
    apply continuous_const.mul
    simpa only [R.coverOneParameter_apply p hp, comp_def, Pi.smul_apply', id_eq] using h
  have hc₀ : c 0 = x := by simp only [c, ofAdd_zero, map_one, mul_one]
  obtain ⟨C, hC, m, hb⟩ := hF (X :: w)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn
    ((R.continuous_coverAlgebraicScale p hp).comp hc).continuousOn
  have hscale (t : ℝ) (ht : t ∈ Metric.closedBall (0 : ℝ) 1) : scale (c t) ≤ B :=
    (le_abs_self _).trans (hB t ht)
  have hD := (sectionRightWord_spec p P τ F).1
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t g => f.val g • (D) w (g⁻¹ * c t))
    (F' := fun t g => f.val g • (D) (X :: w) (g⁻¹ * c t))
    (x₀ := 0) (bound := fun g => (C * B ^ m) * (scale g ^ m * ‖f.val g‖))
    (Metric.closedBall_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t => (continuous_schwartzOrbit p μ f (hD w) (c t)).aestronglyMeasurable)
    (integrable_coverInducedSchwartzRightWord p P τ μ f F hF w (c 0))
    (continuous_schwartzOrbit p μ f (hD (X :: w)) (c 0)).aestronglyMeasurable
    (Eventually.of_forall fun g t ht =>
      norm_coverSchwartzOrbit_le_of_growth p μ f m hC hb g (c t) (hscale t ht))
    ((ParabolicPair.coverSchwartzWeightedNorm_integrable_and_eq p μ f m).1.const_mul _)
    (Eventually.of_forall fun g t _ => by
      simpa only [c, mul_assoc] using
        (hasDerivAt_sectionRightWord_curve p P τ F X w (g⁻¹ * x) t).fun_const_smul (f.val g))).2
  simpa only [hc₀] using h

include hp in
/-- Integrating a Schwartz test against the translates of a normalized
section of polynomial derivative growth gives another normalized section. -/
def coverInducedSchwartzIntegral (hF : HasCoverInducedSectionDerivativeGrowth p P τ F) :
    P.inducedSmooth p τ ν := by
  let I (w : List ↥R.lieAlgebra) (x : E) := ∫ g : E, f.val g • (D) w (g⁻¹ * x) ∂μ
  refine ⟨I [], ⟨⟨I, rfl, continuous_integral_schwartzRightWord p P τ μ f F hp hF,
    hasDerivAt_integral_schwartzRightWord p P τ μ f F hp hF⟩, ?_⟩⟩
  intro x l A n
  let c := Complex.exp (-(ν A + (P.rho A : ℂ)))
  change (∫ g : E, f.val g • F.val (g⁻¹ * (x * (l : E) * P.coverA p A * (n : E))) ∂μ) =
    c • τ l⁻¹ (∫ g : E, f.val g • F.val (g⁻¹ * x) ∂μ)
  have he (g : E) :
      f.val g • F.val (g⁻¹ * (x * (l : E) * P.coverA p A * (n : E))) =
        c • τ l⁻¹ (f.val g • F.val (g⁻¹ * x)) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, F.property.2, map_smul]
    exact smul_comm _ _ _
  have hi : Integrable (fun g : E => f.val g • F.val (g⁻¹ * x)) μ :=
    integrable_coverInducedSchwartzRightWord p P τ μ f F hF [] x
  rw [integral_congr_ae (Eventually.of_forall he), integral_smul,
    (τ l⁻¹).integral_comp_comm hi]

/-- Right derivatives of the integrated section are the integrals of the
corresponding right derivatives of the source section. -/
theorem iteratedRightDerivative_coverInducedSchwartzIntegral
    (hF : HasCoverInducedSectionDerivativeGrowth p P τ F)
    (w : List ↥R.lieAlgebra) (x : E) :
    iteratedRightDerivative γ w
      (coverInducedSchwartzIntegral p P τ μ f F (hp := hp) hF).val x =
      ∫ g : E, f.val g • (D) w (g⁻¹ * x) ∂μ := by
  induction w generalizing x with
  | nil => rfl
  | cons X w ih =>
      change deriv (fun t : ℝ => iteratedRightDerivative γ w
        (coverInducedSchwartzIntegral p P τ μ f F (hp := hp) hF).val (x * γ X (ofAdd t))) 0 = _
      simp only [ih]
      exact (hasDerivAt_integral_schwartzRightWord p P τ μ f F hp hF X w x).deriv

end Langlands.Archimedean
