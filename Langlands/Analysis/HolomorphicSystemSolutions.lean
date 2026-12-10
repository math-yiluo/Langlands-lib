import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Evaluation and bounds for solutions of a holomorphic first-order system -/

noncomputable section

open Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The derivative prescribed by `∂ᵢ F(z) = Aᵢ(z) F(z)`. -/
def systemDerivative (A : ι → (ι → ℂ) → E →L[ℂ] E) (z : ι → ℂ) :
    E →ₗ[ℂ] ((ι → ℂ) →L[ℂ] E) :=
  ∑ i, (ContinuousLinearMap.smulRightₗ (ContinuousLinearMap.proj i)).comp
    (A i z).toLinearMap

theorem systemDerivative_apply (A : ι → (ι → ℂ) → E →L[ℂ] E) (z : ι → ℂ)
    (v : E) (h : ι → ℂ) :
    systemDerivative A z v h = ∑ i, h i • A i z v := by
  simp only [systemDerivative, LinearMap.sum_apply, sum_apply, LinearMap.comp_apply]
  rfl

/-- The linear space of functions solving the homogeneous first-order system on `U`. -/
def holomorphicSystemSolutions (A : ι → (ι → ℂ) → E →L[ℂ] E) (U : Set (ι → ℂ)) :
    Submodule ℂ ((ι → ℂ) → E) where
  carrier := {F | ∀ z ∈ U, HasFDerivAt F (systemDerivative A z (F z)) z}
  zero_mem' := by
    intro z _
    change HasFDerivAt (fun _ : ι → ℂ => (0 : E)) (systemDerivative A z 0) z
    rw [map_zero]
    exact hasFDerivAt_const (𝕜 := ℂ) (x := z) (c := (0 : E))
  add_mem' := by
    intro F G hF hG z hz
    simpa only [Pi.add_apply, map_add] using (hF z hz).add (hG z hz)
  smul_mem' := by
    intro c F hF z hz
    simpa only [Pi.smul_apply, map_smul] using (hF z hz).const_smul c

/-- A solution restricted to the domain of the system. -/
def restrictedHolomorphicSystemSolutions
    (A : ι → (ι → ℂ) → E →L[ℂ] E) (U : Set (ι → ℂ)) : Submodule ℂ (U → E) :=
  (holomorphicSystemSolutions A U).map (LinearMap.funLeft ℂ E Subtype.val)

private theorem norm_systemDerivative_le
    {A : ι → (ι → ℂ) → E →L[ℂ] E} {z : ι → ℂ} {M : ℝ}
    (hA : ∀ i, ‖A i z‖ ≤ M) (v : E) (h : ι → ℂ) :
    ‖systemDerivative A z v h‖ ≤ ((Fintype.card ι : ℝ) * M * ‖h‖) * ‖v‖ := by
  rw [systemDerivative_apply]
  calc
    ‖∑ i, h i • A i z v‖ ≤ ∑ i, ‖h i • A i z v‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, ‖h‖ * (M * ‖v‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm h i)
        (((A i z).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg v)))
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

section Estimate

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {A : ι → (ι → ℂ) → E →L[ℂ] E} {U : Set (ι → ℂ)}

/-- Uniformly bounded coefficients along a segment give exponential control by the value at
its initial point. Applied in logarithmic coordinates, this controls growth near a divisor. -/
theorem norm_le_of_mem_holomorphicSystemSolutions {F : (ι → ℂ) → E}
    (hF : F ∈ holomorphicSystemSolutions A U) {x y : ι → ℂ}
    (hU : segment ℝ x y ⊆ U) {M : ℝ}
    (hA : ∀ z ∈ segment ℝ x y, ∀ i, ‖A i z‖ ≤ M) :
    ‖F y‖ ≤ ‖F x‖ * Real.exp ((Fintype.card ι : ℝ) * M * ‖y - x‖) := by
  let γ : ℝ → (ι → ℂ) := fun t => x + t • (y - x)
  have hγmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ segment ℝ x y := by
    rw [segment_eq_image']
    exact mem_image_of_mem γ ht
  have hγ t : HasDerivAt γ (y - x) t := by
    simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (F ∘ γ) (systemDerivative A (γ t) (F (γ t)) (y - x)) t :=
    ((hF (γ t) (hU (hγmem ht))).restrictScalars ℝ).comp_hasDerivAt t (hγ t)
  have htime := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (le_refl ‖(F ∘ γ) 0‖)
    (fun t ht => by
      rw [add_zero]
      exact norm_systemDerivative_le (hA (γ t) (hγmem (Ico_subset_Icc_self ht)))
        (F (γ t)) (y - x))
    1 (right_mem_Icc.mpr zero_le_one)
  simpa [γ, gronwallBound_ε0] using htime

/-- Evaluation at one point of a convex domain determines a solution on that domain. -/
theorem eqOn_of_mem_holomorphicSystemSolutions {F G : (ι → ℂ) → E}
    (hF : F ∈ holomorphicSystemSolutions A U) (hG : G ∈ holomorphicSystemSolutions A U)
    (hU : Convex ℝ U) (hA : ∀ i, ContinuousOn (A i) U)
    {x : ι → ℂ} (hx : x ∈ U) (heq : F x = G x) : EqOn F G U := by
  intro y hy
  have hseg := hU.segment_subset hx hy
  have hcompact : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  choose K hK using fun i => hcompact.exists_bound_of_continuousOn ((hA i).mono hseg)
  let M := ∑ i, max 0 (K i)
  have hA' z hz i : ‖A i z‖ ≤ M := calc
    ‖A i z‖ ≤ K i := hK i z hz
    _ ≤ max 0 (K i) := le_max_right _ _
    _ ≤ M := Finset.single_le_sum (fun j _ => le_max_left 0 (K j)) (Finset.mem_univ _)
  have hz := norm_le_of_mem_holomorphicSystemSolutions (sub_mem hF hG) hseg hA'
  simpa only [Pi.sub_apply, heq, sub_self, norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero]
    using hz

/-- The dimension of the space of solution restrictions is finite when the value space is. -/
theorem finiteDimensional_restrictedHolomorphicSystemSolutions [FiniteDimensional ℂ E]
    (hU : Convex ℝ U) (hA : ∀ i, ContinuousOn (A i) U) (x : U) :
    FiniteDimensional ℂ (restrictedHolomorphicSystemSolutions A U) := by
  let eval : restrictedHolomorphicSystemSolutions A U →ₗ[ℂ] E :=
    (LinearMap.proj x).comp (restrictedHolomorphicSystemSolutions A U).subtype
  apply FiniteDimensional.of_injective eval
  intro f g hfg
  obtain ⟨F, hF, hf⟩ := f.property
  obtain ⟨G, hG, hg⟩ := g.property
  change (f : U → E) x = (g : U → E) x at hfg
  rw [← hf, ← hg] at hfg
  have h := eqOn_of_mem_holomorphicSystemSolutions hF hG hU hA x.property hfg
  apply Subtype.ext
  rw [← hf, ← hg]
  exact funext fun y => h y.property

end Estimate

end Langlands.Analysis
