import Langlands.Analysis.RayleighMinimizers
import Langlands.Representation.RealReductive.RayleighBracket

/-! # A polynomial lower bound from translated energy estimates -/

set_option autoImplicit false
noncomputable section

open Filter _root_.Topology
open scoped RealInnerProductSpace

namespace Langlands.Analysis.RayleighSystem

variable {ι V H W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (D : RayleighSystem Unit ι V H)

/-- Rescale fixed symmetric operators by the square root of the weight
on the sum of squares. -/
def rescale (a : ℕ → ℝ) : RayleighSystem ℕ ι V H where
  incl := D.incl
  op i n := Real.sqrt (a n) • D.op i ()
  symm i n u v := by
    simp only [LinearMap.smul_apply, map_smul, real_inner_smul_left,
      real_inner_smul_right, D.symm]

theorem laplace_rescale [Fintype ι] (a : ℕ → ℝ) (n : ℕ) (ha : 0 ≤ a n) (u : V) :
    (D.rescale a).laplace n u = a n • D.laplace () u := by
  simp only [rescale, laplace, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    map_smul, smul_smul, Real.mul_self_sqrt ha, Finset.smul_sum]

theorem almostSymmetric_rescale {J : V →ₗ[ℝ] W} {c : ℝ} (h : D.AlmostSymmetric () J c)
    (a : ℕ → ℝ) (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (D.rescale a).AlmostSymmetric n (r • J) (Real.sqrt (a n) * c) := by
  intro i u v
  simp only [rescale, LinearMap.smul_apply, map_smul, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  let b := Real.sqrt (a n)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  convert mul_le_mul_of_nonneg_left (h i u v) (show 0 ≤ r * r * b by positivity) using 1
  · rw [← abs_of_nonneg (show 0 ≤ r * r * b by positivity), ← abs_mul]
    congr 1
    dsimp [b]
    ring
  · dsimp [b]
    ring

end Langlands.Analysis.RayleighSystem

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis
open scoped TensorProduct

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {d : ℕ} {Y : Module.Basis (Fin d) ℝ R.lieAlgebra} {s : Fin d → ℝ}
  {V H W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {D : RayleighSystem Unit (Fin d) V H} {J : V →ₗ[ℝ] W}

private theorem translated_rescale (Y : Module.Basis (Fin d) ℝ R.lieAlgebra)
    (a : ℕ → ℝ) (n : ℕ) (ha : 0 ≤ a n) (g : G) (v : V) :
    translatedRayleighEnergy Y (D.rescale a) g n v = a n * translatedRayleighEnergy Y D g () v := by
  unfold translatedRayleighEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RayleighSystem.rescale, LinearMap.smul_apply]
  simp_rw [smul_comm _ (Real.sqrt (a n)), ← Finset.smul_sum, map_smul, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha]

variable [Module ℂ V] [IsScalarTower ℝ ℂ V]
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "ι𝔤" => UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra)

/-- On a family of normalized Laplacian eigenvectors, a uniform lower bound
on bounded energy sets improves to a polynomial lower bound, provided the
weighted energy estimates pass to inverse adjoint translates. -/
theorem polynomial_bound_of_translatedRayleighEnergy
    (hY : InfinitesimalBound.IsAdapted Y s) (φ : 𝔘 →ₐ[ℂ] Module.End ℂ V)
    (hop : ∀ i v, D.op i () v = Complex.I • φ (ι𝔤 ((1:ℂ) ⊗ₜ[ℝ] Y i)) v)
    (hnorm : ∀ (c : ℂ) v, ‖D.incl (c • v)‖ = ‖c‖ * ‖D.incl v‖)
    (hφ : ∀ u ∈ R.envelopingCenter, ∃ c : ℂ, ∀ v, φ u v = c • v)
    (hJ : ∀ (c : ℂ) v, ‖J (c • v)‖ = ‖c‖ * ‖J v‖)
    {c : ℝ} (hc : 0 ≤ c) (hs : D.AlmostSymmetric () J c)
    {X : Type*} (v : X → V) (E : X → ℝ) (hE : ∀ x, 1 ≤ E x)
    (hu : ∀ x, ‖D.incl (v x)‖ = 1) (hv : ∀ x, D.laplace () (v x) = (E x - 1) • v x)
    (hQ : ∀ B : ℝ, ∃ b : ℝ, 0 < b ∧ ∀ x, E x ≤ B → b ≤ ‖J (v x)‖ ^ 2)
    (htrans : ∀ g : G, ∃ C : ℝ, ∀ (e a t : ℝ), 0 < a → 0 < t →
      (∀ x, 1 ≤ e + a * E x + t * ‖J (v x)‖ ^ 2) → ∀ u,
      ‖D.incl u‖ ^ 2 ≤ (e + a) * ‖D.incl u‖ ^ 2 + a * translatedRayleighEnergy Y D g () u +
        C * (t * ‖J u‖ ^ 2)) :
    ∃ (m : ℕ) (b : ℝ), 0 < b ∧ ∀ x, b ≤ E x ^ m * ‖J (v x)‖ ^ 2 := by
  by_contra hbad
  let Q := fun x => ‖J (v x)‖ ^ 2
  obtain ⟨M⟩ := nonempty_rayleighMinimizers (Q := Q) hE hQ hbad
  let z := fun n => (Real.sqrt (M.a n) : ℂ) * Complex.I
  let L := fun n => Real.sqrt (M.t n) • J
  have hz : Tendsto (fun n => Real.sqrt (M.a n)) atTop (𝓝 0) := by
    simpa using M.scale.sqrt
  have hz' : Tendsto z atTop (𝓝 0) := by
    simpa [z] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hz).mul_const Complex.I
  have hzop (i n u) : (D.rescale M.a).op i n u = z n • φ (ι𝔤 ((1:ℂ) ⊗ₜ[ℝ] Y i)) u := by
    simp only [RayleighSystem.rescale, LinearMap.smul_apply, hop, z, mul_smul]
    rw [← IsScalarTower.algebraMap_smul ℂ (Real.sqrt (M.a n))]
    rfl
  have hL (n : ℕ) (u : V) : ‖L n u‖ ^ 2 = M.t n * ‖J u‖ ^ 2 := by
    simp only [L, LinearMap.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (M.t_pos n).le]
  have he := M.small.add M.scale
  rw [add_zero] at he
  have hb := M.scale.const_sub 1
  rw [sub_zero] at hb
  refine false_of_scaled_rayleigh_eigenvectors (L := L) (v := fun n => v (M.x n)) hY φ z hzop
    hnorm hφ hz' he ?_ ?_ ?_ (.of_forall fun n => hu (M.x n)) hb (.of_forall fun n => ?_) ?_
  · intro g
    obtain ⟨C, hC⟩ := htrans g
    refine ⟨C, .of_forall fun n u => ?_⟩
    rw [translated_rescale Y M.a n (M.a_pos n).le, hL]
    exact hC _ _ _ (M.a_pos n) (M.t_pos n) (M.lower n) u
  · intro n r u
    simp only [L, LinearMap.smul_apply, norm_smul, hJ]
    ring
  · have hsmall := (hz.mul_const c).const_mul (Fintype.card (Fin d) : ℝ)
    rw [zero_mul, mul_zero] at hsmall
    filter_upwards [hsmall.eventually (ge_mem_nhds zero_lt_one)] with n hn
    exact (D.almostSymmetric_rescale hs M.a n _ (Real.sqrt_nonneg (M.t n))).energyBound
      (mul_nonneg (Real.sqrt_nonneg _) hc) hn
  · rw [D.laplace_rescale M.a n (M.a_pos n).le, hv, smul_smul, mul_sub, M.unit, mul_one]
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hl := M.small.sqrt
    simp only [Real.sqrt_zero] at hl
    refine hl.congr fun n => ?_
    change Real.sqrt (M.t n * ‖J (v (M.x n))‖ ^ 2) = _
    rw [← hL, Real.sqrt_sq (norm_nonneg _)]

end Langlands.RealReductive.RealReductiveGroup
