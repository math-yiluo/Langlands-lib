import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# The Frobenius transform of an equivariant family in `L²` of a compact group

Let `K` be a compact second countable group with an invariant probability measure `μ`, let
`τ : K → GL_d(ℂ)` be a continuous matrix representation and let `f₁, …, f_d ∈ L²(K, E)`. The
Frobenius transform is the linear map `(Fin d → ℂ) → E`,
`x ↦ ∫_K ∑ⱼ (τ(k) x)ⱼ fⱼ(k) dk` (`frobenius`), where `F(x) = ∑ⱼ xⱼ fⱼ`. An `L²` class has no
value at the identity, so the transform averages `k ↦ F(τ(k) x)(k)` instead. For a
`τ`-equivariant family, `F(x)` agrees almost everywhere with the continuous function
`y ↦ frobenius (τ(y⁻¹) x)` (`ae_eq_frobenius`), whose value at the identity is the transform;
the integrand itself is constant only almost everywhere.

* `frobenius_mulVec`: if every `fⱼ` satisfies `fⱼ(y m⁻¹) = A fⱼ(y)` almost everywhere, then
  `frobenius (τ(m) x) = A (frobenius x)`.
* `ae_eq_frobenius`: if `F` is `τ`-equivariant for left translation,
  `F(τ(k) x) = F(x)(k⁻¹ ·)`, then `F(x)(y) = frobenius (τ(y⁻¹) x)` for almost every `y`. In
  particular `F` vanishes when its Frobenius transform does
  (`eq_zero_of_frobenius_eq_zero`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Langlands.CompactFrobenius

open MeasureTheory MeasureTheory.Measure Filter
open scoped Matrix ENNReal

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {d : ℕ}

/-- The integrand `k ↦ ∑ⱼ (τ(k) x)ⱼ fⱼ(k)` of the Frobenius transform. -/
def integrand (τ : K →* Matrix (Fin d) (Fin d) ℂ) (f : Fin d → Lp E 2 μ) (x : Fin d → ℂ)
    (k : K) : E :=
  ∑ j, (τ k *ᵥ x) j • f j k

omit [CompactSpace K] [SecondCountableTopology K] [BorelSpace K] [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem continuous_mulVec_apply (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ)
    (x : Fin d → ℂ) (j : Fin d) : Continuous fun k => (τ k *ᵥ x) j :=
  (continuous_apply j).comp (hτ.matrix_mulVec continuous_const)

theorem integrable_smul {φ : K → ℂ} (hφ : Continuous φ) (f : Lp E 2 μ) :
    Integrable (fun k => φ k • f k) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hf : Integrable (f : K → E) μ := (Lp.memLp f).integrable (by norm_num)
  exact hf.bdd_smul C hφ.aestronglyMeasurable
    (Eventually.of_forall fun k => hC k (Set.mem_univ k))

theorem integrable_integrand (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ)
    (f : Fin d → Lp E 2 μ) (x : Fin d → ℂ) : Integrable (integrand μ τ f x) μ :=
  integrable_finsetSum _ fun j _ => integrable_smul μ (continuous_mulVec_apply τ hτ x j) (f j)

/-- **The Frobenius transform** `x ↦ ∫_K ∑ⱼ (τ(k) x)ⱼ fⱼ(k) dk`. -/
def frobenius (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ) (f : Fin d → Lp E 2 μ) :
    (Fin d → ℂ) →ₗ[ℂ] E where
  toFun x := ∫ k, integrand μ τ f x k ∂μ
  map_add' x y := by
    rw [← integral_add (integrable_integrand μ τ hτ f x) (integrable_integrand μ τ hτ f y)]
    congr 1
    funext k
    simp only [integrand, Matrix.mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    rw [RingHom.id_apply, ← integral_smul]
    congr 1
    funext k
    simp only [integrand, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum]

theorem frobenius_apply (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ)
    (f : Fin d → Lp E 2 μ) (x : Fin d → ℂ) :
    frobenius μ τ hτ f x = ∫ k, ∑ j, (τ k *ᵥ x) j • f j k ∂μ :=
  rfl

omit [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [CompleteSpace E] in
theorem integrand_add_ae (τ : K →* Matrix (Fin d) (Fin d) ℂ) (f g : Fin d → Lp E 2 μ)
    (x : Fin d → ℂ) :
    integrand μ τ (f + g) x =ᵐ[μ] integrand μ τ f x + integrand μ τ g x := by
  have h : ∀ᵐ k ∂μ, ∀ j, (f j + g j) k = f j k + g j k :=
    ae_all_iff.mpr fun j => Lp.coeFn_add (f j) (g j)
  filter_upwards [h] with k hk
  simp only [integrand, Pi.add_apply, hk, smul_add, Finset.sum_add_distrib]

omit [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [CompleteSpace E] in
theorem integrand_smul_ae (τ : K →* Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (f : Fin d → Lp E 2 μ)
    (x : Fin d → ℂ) :
    integrand μ τ (c • f) x =ᵐ[μ] c • integrand μ τ f x := by
  have h : ∀ᵐ k ∂μ, ∀ j, (c • f j) k = c • f j k :=
    ae_all_iff.mpr fun j => Lp.coeFn_smul c (f j)
  filter_upwards [h] with k hk
  simp only [integrand, Pi.smul_apply, hk, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem frobenius_add (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ)
    (f g : Fin d → Lp E 2 μ) :
    frobenius μ τ hτ (f + g) = frobenius μ τ hτ f + frobenius μ τ hτ g := by
  refine LinearMap.ext fun x => ?_
  change ∫ k, integrand μ τ (f + g) x k ∂μ =
    ∫ k, integrand μ τ f x k ∂μ + ∫ k, integrand μ τ g x k ∂μ
  rw [integral_congr_ae (integrand_add_ae μ τ f g x),
    integral_add' (integrable_integrand μ τ hτ f x) (integrable_integrand μ τ hτ g x)]

theorem frobenius_smul (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ) (c : ℂ)
    (f : Fin d → Lp E 2 μ) : frobenius μ τ hτ (c • f) = c • frobenius μ τ hτ f := by
  refine LinearMap.ext fun x => ?_
  change ∫ k, integrand μ τ (c • f) x k ∂μ = c • ∫ k, integrand μ τ f x k ∂μ
  rw [integral_congr_ae (integrand_smul_ae μ τ c f x), ← integral_smul]
  rfl

/-- **Covariance of the Frobenius transform.** If `fⱼ(y m⁻¹) = A fⱼ(y)` for almost every `y` and
every `j`, then `frobenius (τ(m) x) = A (frobenius x)`. -/
theorem frobenius_mulVec (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ)
    (f : Fin d → Lp E 2 μ) (m : K) (A : E →L[ℂ] E)
    (hf : ∀ j, (fun y => f j (y * m⁻¹)) =ᵐ[μ] fun y => A (f j y)) (x : Fin d → ℂ) :
    frobenius μ τ hτ f (τ m *ᵥ x) = A (frobenius μ τ hτ f x) := by
  change ∫ k, integrand μ τ f (τ m *ᵥ x) k ∂μ = A (∫ k, integrand μ τ f x k ∂μ)
  rw [← ContinuousLinearMap.integral_comp_comm A (integrable_integrand μ τ hτ f x)]
  have h1 : (fun k => integrand μ τ f (τ m *ᵥ x) k) =
      fun k => ∑ j, (τ (k * m) *ᵥ x) j • f j k := by
    funext k
    simp only [integrand, Matrix.mulVec_mulVec, map_mul]
  rw [h1, ← integral_mul_right_eq_self (fun k => ∑ j, (τ (k * m) *ᵥ x) j • f j k) m⁻¹]
  apply integral_congr_ae
  have hall : ∀ᵐ y ∂μ, ∀ j, f j (y * m⁻¹) = A (f j y) := ae_all_iff.mpr hf
  filter_upwards [hall] with y hy
  simp only [inv_mul_cancel_right, integrand, _root_.map_sum, ContinuousLinearMap.map_smul, hy]

/-- **Recovering an equivariant family from its Frobenius transform.** If
`∑ⱼ (τ(k) x)ⱼ fⱼ = ∑ⱼ xⱼ fⱼ(k⁻¹ ·)` almost everywhere for all `k` and `x`, then
`∑ⱼ xⱼ fⱼ(y) = frobenius (τ(y⁻¹) x)` for almost every `y`. -/
theorem ae_eq_frobenius (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ)
    (f : Fin d → Lp E 2 μ)
    (hT : ∀ (k : K) (x : Fin d → ℂ),
      (fun y => ∑ j, (τ k *ᵥ x) j • f j y) =ᵐ[μ] fun y => ∑ j, x j • f j (k⁻¹ * y))
    (x : Fin d → ℂ) :
    (fun y => ∑ j, x j • f j y) =ᵐ[μ] fun y => frobenius μ τ hτ f (τ y⁻¹ *ᵥ x) := by
  set g : K → E := fun y => ∑ j, x j • f j y with hg
  set Φ : K × K → E := fun p => ∑ j, (τ p.1 *ᵥ x) j • f j (p.1 * p.2) with hΦ
  have hstep : ∀ k : K, ∀ᵐ y ∂μ, Φ (k, y) = g y := by
    intro k
    have h := (measurePreserving_mul_left μ k).quasiMeasurePreserving.ae (hT k x)
    filter_upwards [h] with y hy
    simpa only [hΦ, hg, inv_mul_cancel_left] using hy
  have hgm : StronglyMeasurable g :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ => (Lp.stronglyMeasurable (f j)).const_smul (x j)
  have hΦm : StronglyMeasurable Φ :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ =>
      ((continuous_mulVec_apply τ hτ x j).comp continuous_fst).stronglyMeasurable.smul
        ((Lp.stronglyMeasurable (f j)).comp_measurable measurable_mul)
  have hS : MeasurableSet {p : K × K | Φ (p.1, p.2) = g p.2} :=
    hΦm.measurableSet_eq_fun (hgm.comp_measurable measurable_snd)
  have hswap : ∀ᵐ y ∂μ, ∀ᵐ k ∂μ, Φ (k, y) = g y :=
    (Measure.ae_ae_comm hS).mp (Eventually.of_forall hstep)
  filter_upwards [hswap] with y hy
  have h1 : ∫ k, Φ (k, y) ∂μ = g y := by
    rw [integral_congr_ae hy]
    simp
  rw [← h1, frobenius_apply,
    ← integral_mul_right_eq_self (fun k => ∑ j, (τ k *ᵥ (τ y⁻¹ *ᵥ x)) j • f j k) y]
  congr 1
  funext k
  simp only [hΦ, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel_right]

/-- **An equivariant family with vanishing Frobenius transform vanishes.** -/
theorem eq_zero_of_frobenius_eq_zero (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ)
    (f : Fin d → Lp E 2 μ)
    (hT : ∀ (k : K) (x : Fin d → ℂ),
      (fun y => ∑ j, (τ k *ᵥ x) j • f j y) =ᵐ[μ] fun y => ∑ j, x j • f j (k⁻¹ * y))
    (h0 : frobenius μ τ hτ f = 0) (i : Fin d) : f i = 0 := by
  classical
  have h := ae_eq_frobenius μ τ hτ f hT (Pi.single i 1)
  simp only [h0, LinearMap.zero_apply] at h
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [h] with y hy
  simpa [Pi.single_apply] using hy

end Langlands.CompactFrobenius
