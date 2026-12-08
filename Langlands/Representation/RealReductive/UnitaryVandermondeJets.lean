import Langlands.Representation.RealReductive.UnitaryCartan.Vandermonde
import Langlands.Representation.RealReductive.UnitaryCartan
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # The collision derivative of the unitary Vandermonde product -/

noncomputable section

open Filter
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

private def vandermondeFactor (r : ι × Fin n × Fin n) (θ : TorusAngles ι n) : ℂ :=
  if r.2.1 < r.2.2 then circlePoint (θ (r.1, r.2.1)) - circlePoint (θ (r.1, r.2.2)) else 1

omit [DecidableEq ι] in
private theorem contDiff_vandermondeFactor (r : ι × Fin n × Fin n) :
    ContDiff ℝ ∞ (vandermondeFactor r) := by
  have h (a : ι × Fin n) : ContDiff ℝ ∞ (fun θ : TorusAngles ι n => circlePoint (θ a)) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_apply ℝ (fun _ : ι × Fin n => ℝ) a)).mul contDiff_const)
  unfold vandermondeFactor
  by_cases hr : r.2.1 < r.2.2
  · simpa only [ite_eq_left hr] using (h (r.1, r.2.1)).sub (h (r.1, r.2.2))
  · simp only [ite_eq_right hr]
    exact contDiff_const

omit [DecidableEq ι] in
private theorem vandermonde_eq_prod :
    vandermonde ι n = fun θ => ∏ r : ι × Fin n × Fin n, vandermondeFactor r θ := by
  funext θ
  rw [Fintype.prod_prod_type]
  simp_rw [Fintype.prod_prod_type]
  rfl

omit [DecidableEq ι] in
/-- The Vandermonde in angle coordinates is smooth. -/
theorem contDiff_vandermonde : ContDiff ℝ ∞ (vandermonde ι n) := by
  rw [vandermonde_eq_prod]
  exact contDiff_prod fun r _ => contDiff_vandermondeFactor r

private theorem lower_derivatives_prod_eq_zero
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq J]
    (x : E) (s : Finset J) (f : J → E → ℂ) (hs : ∀ i ∈ s, ContDiff ℝ ∞ (f i))
    (hz : ∀ i ∈ s, f i x = 0) (k : ℕ) (hk : k < s.card) :
    iteratedFDeriv ℝ k (fun y => ∏ i ∈ s, f i y) x = 0 := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp at hk
  | insert j s hj ih =>
    have hjs := hs j (Finset.mem_insert_self _ _)
    have hss (i) (hi : i ∈ s) := hs i (Finset.mem_insert_of_mem hi)
    have hzs (i) (hi : i ∈ s) := hz i (Finset.mem_insert_of_mem hi)
    simp only [Finset.card_insert_of_notMem hj] at hk
    simp only [Finset.prod_insert hj]
    have hbound := norm_iteratedFDeriv_mul_le hjs (contDiff_prod hss) x (n := k) (by simp)
    apply norm_le_zero_iff.mp
    refine hbound.trans_eq (Finset.sum_eq_zero fun i hiRange => ?_)
    by_cases hi : i = 0
    · subst i
      rw [norm_iteratedFDeriv_zero, hz j (Finset.mem_insert_self _ _), norm_zero, mul_zero,
        zero_mul]
    · have hle : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hiRange)
      rw [ih hss hzs (k - i) (by omega), norm_zero, mul_zero]

/-- All derivatives below the number of collision roots vanish at the collision point. -/
theorem iteratedFDeriv_vandermonde_eq_zero_of_lt (θ₀ : TorusAngles ι n) {k : ℕ}
    (hk : k < (collisionRoots ι n θ₀).card) : iteratedFDeriv ℝ k (vandermonde ι n) θ₀ = 0 := by
  classical
  let collides (r : ι × Fin n × Fin n) :=
    r.2.1 < r.2.2 ∧ circlePoint (θ₀ (r.1, r.2.1)) = circlePoint (θ₀ (r.1, r.2.2))
  let g (θ : TorusAngles ι n) := ∏ r ∈ collisionRoots ι n θ₀, vandermondeFactor r θ
  let h (θ : TorusAngles ι n) :=
    ∏ r ∈ Finset.univ.filter (fun r => ¬ collides r), vandermondeFactor r θ
  have hprod : vandermonde ι n = fun θ => g θ * h θ := by
    funext θ
    rw [vandermonde_eq_prod]
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ collides _).symm
  have hg (j : ℕ) (hj : j < (collisionRoots ι n θ₀).card) :
      iteratedFDeriv ℝ j g θ₀ = 0 :=
    lower_derivatives_prod_eq_zero θ₀ _ _ (fun r _ => contDiff_vandermondeFactor r)
      (fun r hr => by
        have hr' := (Finset.mem_filter.mp hr).2
        simp only [vandermondeFactor, ite_eq_left hr'.1, hr'.2, sub_self]) j hj
  rw [hprod]
  have hbound := norm_iteratedFDeriv_mul_le (f := g) (g := h)
    (contDiff_prod fun r _ => contDiff_vandermondeFactor r)
    (contDiff_prod fun r _ => contDiff_vandermondeFactor r) θ₀ (n := k) (by simp)
  apply norm_le_zero_iff.mp
  refine hbound.trans_eq (Finset.sum_eq_zero fun j hj => ?_)
  rw [hg j (by have := Finset.mem_range.mp hj; omega), norm_zero, mul_zero, zero_mul]

/-- At the collision point, the collision derivative of `V * F` uses only the value of `F`. -/
theorem collisionDerivative_vandermonde_mul_of_contDiff (θ₀ : TorusAngles ι n) {F : TorusAngles ι n → ℂ}
    (hF : ContDiff ℝ ∞ F) :
    collisionDerivative ι n θ₀ (fun θ => vandermonde ι n θ * F θ) θ₀ =
      collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ * F θ₀ :=
  collisionDerivative_vandermonde_mul θ₀ hF.contDiffAt

/-- At a fixed collision root set, evaluation of the corresponding derivative is continuous. -/
theorem continuous_collisionDerivative (θ₀ : TorusAngles ι n) {F : TorusAngles ι n → ℂ}
    (hF : ContDiff ℝ ∞ F) : Continuous (collisionDerivative ι n θ₀ F) :=
  (hF.continuous_iteratedFDeriv (by simp)).eval continuous_const

/-- A limit of collision derivatives on the regular locus determines the smooth factor's value. -/
theorem value_eq_of_tendsto_collisionDerivative (θ₀ : TorusAngles ι n)
    {F Ψ : TorusAngles ι n → ℂ} {a : ℂ} (hF : ContDiff ℝ ∞ F)
    (hΨ : Set.EqOn Ψ (fun θ => vandermonde ι n θ * F θ) {θ | vandermonde ι n θ ≠ 0})
    (hV : collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ ≠ 0)
    (hlim : Tendsto (collisionDerivative ι n θ₀ Ψ) (𝓝[{θ | vandermonde ι n θ ≠ 0}] θ₀)
      (𝓝 (collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ * a))) : F θ₀ = a := by
  let s := {θ | vandermonde ι n θ ≠ 0}
  let k := (collisionRoots ι n θ₀).card
  have hopen : IsOpen s := isOpen_ne_fun contDiff_vandermonde.continuous continuous_const
  have : (𝓝[s] θ₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    by_contra hθ₀
    have hlocal : vandermonde ι n =ᶠ[𝓝 θ₀] (fun _ => 0) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hθ₀] with θ hθ
      by_contra hne
      exact hθ (subset_closure hne)
    apply hV
    unfold collisionDerivative
    change iteratedFDeriv ℝ k (vandermonde ι n) θ₀ _ = 0
    have hzero (j : ℕ) :
        iteratedFDeriv ℝ j (fun _ : TorusAngles ι n => (0 : ℂ)) θ₀ = 0 := by
      cases j with
      | zero => ext v; simp
      | succ j => simp
    rw [(hlocal.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, hzero, zero_apply]
  have hderiv : collisionDerivative ι n θ₀ Ψ =ᶠ[𝓝[s] θ₀]
      collisionDerivative ι n θ₀ (fun θ => vandermonde ι n θ * F θ) := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hmem : ∀ᶠ θ' in 𝓝 θ, θ' ∈ s := hopen.mem_nhds hθ
    have hlocal : Ψ =ᶠ[𝓝 θ] (fun θ => vandermonde ι n θ * F θ) :=
      hmem.mono fun _ hθ' => hΨ hθ'
    unfold collisionDerivative
    rw [(hlocal.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  have hcont := continuous_collisionDerivative θ₀ (contDiff_vandermonde.mul hF)
  have heq := tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hlim.congr' hderiv)
  rw [collisionDerivative_vandermonde_mul_of_contDiff θ₀ hF] at heq
  exact mul_left_cancel₀ hV heq

/-- The leading collision derivative of the Vandermonde times a smooth factor. -/
def UnitaryCollisionLeibnizStatement (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) : Prop :=
  ∀ (θ₀ : TorusAngles ι n) (F : TorusAngles ι n → ℂ), ContDiff ℝ ∞ F →
    collisionDerivative ι n θ₀ (fun θ => vandermonde ι n θ * F θ) θ₀ =
      collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ * F θ₀

/-- The collision derivative applies entirely to the Vandermonde factor. -/
theorem unitaryCollisionLeibniz :
    UnitaryCollisionLeibnizStatement ι n :=
  fun θ₀ _ hF => collisionDerivative_vandermonde_mul_of_contDiff θ₀ hF

end Langlands.RealReductive
