import Langlands.Representation.RealReductive.InfinitesimalFactorialBound
import Langlands.Representation.RealReductive.Pair
import Langlands.Representation.Archimedean.WignerLemma

/-!
# The Casimir element of the trace form as a tensor

For a basis `Y` of `𝔤` orthonormal for `R.lieTraceForm` and adapted to `𝔤 = 𝔨₀ ⊕ 𝔭` with signs
`s`, the Casimir element `R.casimir Y s = ∑ₐ sₐ (1 ⊗ Yₐ)²` is the image in `U(𝔤_ℂ)` of the tensor
`∑ₐ aₐ ⊗ bₐ ∈ 𝔤_ℂ ⊗ 𝔤_ℂ` with `aₐ = sₐ (1 ⊗ Yₐ)` (`casimirLeft`) and `bₐ = 1 ⊗ Yₐ`
(`casimirRight`). This module proves that the tensor is symmetric, `𝔤_ℂ`-invariant and
`Ad(K)`-invariant, and that `∑ₐ π(aₐ) π(bₐ)` is `π(R.casimir Y s)`: the hypotheses on Casimir
data in the module `Langlands.Representation.Archimedean.DolbeaultCasimirVanishingStatement`.
-/

noncomputable section

namespace Langlands.RealReductive

open scoped TensorProduct
open Langlands.Archimedean

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- A sum `∑ᵢ εᵢ (B(∑ⱼ aⱼᵢ Dⱼ, Dᵢ) + B(Dᵢ, ∑ⱼ aⱼᵢ Dⱼ))` of a bilinear map `B` vanishes when
`εᵢ aⱼᵢ + εⱼ aᵢⱼ = 0`. -/
theorem sum_smul_bilin_symm_eq_zero {M P : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup P] [Module ℂ P] (B : M →ₗ[ℂ] M →ₗ[ℂ] P) {N : ℕ} (D : Fin N → M)
    (ε : Fin N → ℂ) (a : Fin N → Fin N → ℂ) (h : ∀ i j, ε i * a j i + ε j * a i j = 0) :
    ∑ i, ε i • (B (∑ j, a j i • D j) (D i) + B (D i) (∑ j, a j i • D j)) = 0 := by
  have h1 : ∀ i, ε i • (B (∑ j, a j i • D j) (D i) + B (D i) (∑ j, a j i • D j)) =
      ∑ j, (ε i * a j i) • (B (D j) (D i) + B (D i) (D j)) := by
    intro i
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_add, smul_smul, Finset.sum_add_distrib]
  simp only [h1]
  set S := ∑ i, ∑ j, (ε i * a j i) • (B (D j) (D i) + B (D i) (D j)) with hS
  have h2 : S = ∑ i, ∑ j, (ε j * a i j) • (B (D j) (D i) + B (D i) (D j)) := by
    rw [hS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm]
  have h3 : S + S = 0 := by
    calc S + S = ∑ i, ∑ j, (ε i * a j i + ε j * a i j) • (B (D j) (D i) + B (D i) (D j)) := by
          nth_rewrite 2 [h2]
          rw [hS, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [add_smul]
      _ = 0 := by simp [h]
  have h4 : (2 : ℂ) • S = 0 := by rw [two_smul, h3]
  have h5 : S = (2 : ℂ)⁻¹ • ((2 : ℂ) • S) := by
    rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [h5, h4, smul_zero]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

/-- The first factors `aₐ = sₐ (1 ⊗ Yₐ)` of the Casimir tensor. -/
def casimirLeft {N : ℕ} (Y : Fin N → R.lieAlgebra) (s : Fin N → ℝ) :
    Fin N → R.complexLieAlgebra :=
  fun a => (s a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y a)

/-- The second factors `bₐ = 1 ⊗ Yₐ` of the Casimir tensor. -/
def casimirRight {N : ℕ} (Y : Fin N → R.lieAlgebra) : Fin N → R.complexLieAlgebra :=
  fun a => (1 : ℂ) ⊗ₜ[ℝ] Y a

variable {R}

/-- `∑ₐ π(aₐ) π(bₐ) = π(R.casimir Y s)`. -/
theorem casimirOperator_casimirLeft {V : Type w} [AddCommGroup V] [Module ℂ V]
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) {N : ℕ} (Y : Fin N → R.lieAlgebra)
    (s : Fin N → ℝ) :
    casimirOperator (R.casimirLeft Y s) (R.casimirRight Y) dπ =
      UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) := by
  simp only [casimirOperator, lift_casimir, casimirLeft, casimirRight, map_smul, smul_mul_assoc]

/-- The Casimir tensor is symmetric. -/
theorem sum_casimirLeft_tmul_comm {N : ℕ} (Y : Fin N → R.lieAlgebra) (s : Fin N → ℝ) :
    ∑ a, R.casimirLeft Y s a ⊗ₜ[ℂ] R.casimirRight Y a =
      ∑ a, R.casimirRight Y a ⊗ₜ[ℂ] R.casimirLeft Y s a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [casimirLeft, casimirRight, TensorProduct.smul_tmul]

/-- `1 ⊗ X` in the basis `1 ⊗ Yₐ`, with the coefficients of the trace form. -/
theorem one_tmul_eq_sum {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) (X : R.lieAlgebra) :
    (1 : ℂ) ⊗ₜ[ℝ] X = ∑ j, (R.lieTraceForm (Y j) X : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y j) := by
  conv_lhs => rw [← Y.sum_repr X]
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [R.one_tmul_smul, repr_eq_lieTraceForm hY]

/-- **The Casimir tensor is `𝔤_ℂ`-invariant**:
`∑ₐ ([x, aₐ] ⊗ bₐ + aₐ ⊗ [x, bₐ]) = 0` for every `x ∈ 𝔤_ℂ`. -/
theorem sum_lie_casimirLeft_tmul_eq_zero {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) {s : Fin N → ℝ}
    (hs : ∀ a, (s a = 1 ∧ Y a ∈ R.pSpace) ∨ (s a = -1 ∧ Y a ∈ R.realKAlgebra))
    (x : R.complexLieAlgebra) :
    ∑ a, (⁅x, R.casimirLeft Y s a⁆ ⊗ₜ[ℂ] R.casimirRight Y a +
      R.casimirLeft Y s a ⊗ₜ[ℂ] ⁅x, R.casimirRight Y a⁆) = 0 := by
  have hdag : ∀ a, R.dagger (Y a : 𝔸) = s a • (Y a : 𝔸) := fun a =>
    (R.dagger_eq_smul_of_adapted hs a).1
  have hss : ∀ a, s a * s a = 1 := fun a => (R.dagger_eq_smul_of_adapted hs a).2
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    let e : Fin N → R.complexLieAlgebra := fun j => (1 : ℂ) ⊗ₜ[ℝ] Y j
    let c : Fin N → Fin N → ℂ := fun j i => z * (R.lieTraceForm (Y j) ⁅X, Y i⁆ : ℂ)
    have hbr : ∀ i, ⁅z ⊗ₜ[ℝ] X, (1 : ℂ) ⊗ₜ[ℝ] Y i⁆ = ∑ j, c j i • e j := by
      intro i
      rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
      have hz : z ⊗ₜ[ℝ] ⁅X, Y i⁆ = z • ((1 : ℂ) ⊗ₜ[ℝ] ⁅X, Y i⁆) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz, one_tmul_eq_sum hY, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
    have hterm : ∀ i, ⁅z ⊗ₜ[ℝ] X, R.casimirLeft Y s i⁆ ⊗ₜ[ℂ] R.casimirRight Y i +
        R.casimirLeft Y s i ⊗ₜ[ℂ] ⁅z ⊗ₜ[ℝ] X, R.casimirRight Y i⁆ =
        (s i : ℂ) • (TensorProduct.mk ℂ R.complexLieAlgebra R.complexLieAlgebra
          (∑ j, c j i • e j) (e i) +
          TensorProduct.mk ℂ R.complexLieAlgebra R.complexLieAlgebra (e i) (∑ j, c j i • e j)) := by
      intro i
      have hsl : ⁅z ⊗ₜ[ℝ] X, (s i : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y i)⁆ =
          (s i : ℂ) • ⁅z ⊗ₜ[ℝ] X, (1 : ℂ) ⊗ₜ[ℝ] Y i⁆ := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
          LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm]
      simp only [casimirLeft, casimirRight, TensorProduct.mk_apply]
      rw [hsl, hbr i, smul_add, TensorProduct.smul_tmul' (s i : ℂ) (∑ j, c j i • e j) (e i),
        TensorProduct.smul_tmul' (s i : ℂ) (e i) (∑ j, c j i • e j)]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    refine sum_smul_bilin_symm_eq_zero _ e _ c fun i j => ?_
    have h := sign_mul_lieTraceForm_antisymm hdag hss X i j
    have h' : ((s i * R.lieTraceForm (Y j) ⁅X, Y i⁆ + s j * R.lieTraceForm (Y i) ⁅X, Y j⁆ : ℝ) :
        ℂ) = 0 := by
      rw [h, Complex.ofReal_zero]
    push_cast at h'
    simp only [c]
    linear_combination z * h'
  | add x y hx hy =>
    have hsplit : ∀ a, ⁅x + y, R.casimirLeft Y s a⁆ ⊗ₜ[ℂ] R.casimirRight Y a +
        R.casimirLeft Y s a ⊗ₜ[ℂ] ⁅x + y, R.casimirRight Y a⁆ =
        (⁅x, R.casimirLeft Y s a⁆ ⊗ₜ[ℂ] R.casimirRight Y a +
          R.casimirLeft Y s a ⊗ₜ[ℂ] ⁅x, R.casimirRight Y a⁆) +
        (⁅y, R.casimirLeft Y s a⁆ ⊗ₜ[ℂ] R.casimirRight Y a +
          R.casimirLeft Y s a ⊗ₜ[ℂ] ⁅y, R.casimirRight Y a⁆) := by
      intro a
      rw [add_lie, add_lie, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_add_distrib, hx, hy, add_zero]

/-- The coefficients `Dᵢⱼ = ⟨Yᵢ, Ad(k) Yⱼ⟩` of `Ad(k)` satisfy `∑ⱼ sⱼ Dᵢⱼ Dₗⱼ = sᵢ δᵢₗ`. -/
theorem sum_sign_mul_adjoint_coeff {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) {s : Fin N → ℝ}
    (hs : ∀ a, (s a = 1 ∧ Y a ∈ R.pSpace) ∨ (s a = -1 ∧ Y a ∈ R.realKAlgebra))
    (k : R.maximalCompact) (i l : Fin N) :
    ∑ j, s j * R.lieTraceForm (Y i) (R.maximalCompactAdjoint k (Y j)) *
      R.lieTraceForm (Y l) (R.maximalCompactAdjoint k (Y j)) = if i = l then s i else 0 := by
  set D : Fin N → Fin N → ℝ := fun i j => R.lieTraceForm (Y i) (R.maximalCompactAdjoint k (Y j))
    with hD
  -- `D i j = 0` unless `Yᵢ` and `Ad(k) Yⱼ` have the same sign
  have hsign : ∀ i j, s j * D i j = s i * D i j := by
    intro i j
    have hcomm : ∀ W Z : R.lieAlgebra, R.lieTraceForm W Z = R.lieTraceForm Z W := fun W Z =>
      involutionTraceForm_comm R.dagger (W : 𝔸) (Z : 𝔸)
    rcases hs i with ⟨hi, hYi⟩ | ⟨hi, hYi⟩ <;> rcases hs j with ⟨hj, hYj⟩ | ⟨hj, hYj⟩
    · rw [hi, hj]
    · have hk := R.maximalCompactAdjoint_mem_realKAlgebra k hYj
      have h0 : D i j = 0 := by
        simp only [hD]
        rw [hcomm]
        exact R.lieTraceForm_eq_zero_of_mem hk hYi
      rw [h0, mul_zero, mul_zero]
    · have hk := InfinitesimalBound.maximalCompactAdjoint_mem_pSpace k hYj
      have h0 : D i j = 0 := R.lieTraceForm_eq_zero_of_mem hYi hk
      rw [h0, mul_zero, mul_zero]
    · rw [hi, hj]
  have hinv : ∀ y : R.lieAlgebra,
      R.maximalCompactAdjoint k⁻¹ (R.maximalCompactAdjoint k y) = y := by
    intro y
    rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hDinv : ∀ i j, D i j = R.lieTraceForm (Y j) (R.maximalCompactAdjoint k⁻¹ (Y i)) := by
    intro i j
    simp only [hD]
    rw [← R.lieTraceForm_maximalCompactAdjoint k⁻¹, hinv]
    exact involutionTraceForm_comm R.dagger _ _
  calc ∑ j, s j * D i j * D l j = s i * ∑ j, D i j * D l j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsign i j]
        ring
    _ = s i * R.lieTraceForm (R.maximalCompactAdjoint k⁻¹ (Y i))
          (R.maximalCompactAdjoint k⁻¹ (Y l)) := by
        rw [← sum_lieTraceForm_mul hY]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hDinv i j, hDinv l j]
        simp only [lieTraceForm]
        rw [involutionTraceForm_comm R.dagger (Y j : 𝔸),
          involutionTraceForm_comm R.dagger (Y j : 𝔸)]
    _ = if i = l then s i else 0 := by
        rw [R.lieTraceForm_maximalCompactAdjoint, hY]
        split_ifs <;> ring

/-- **The Casimir tensor is `Ad(K)`-invariant**:
`∑ₐ Ad(k) aₐ ⊗ Ad(k) bₐ = ∑ₐ aₐ ⊗ bₐ` for every `k ∈ K`. -/
theorem sum_pairAdjoint_casimirLeft_tmul {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) {s : Fin N → ℝ}
    (hs : ∀ a, (s a = 1 ∧ Y a ∈ R.pSpace) ∨ (s a = -1 ∧ Y a ∈ R.realKAlgebra))
    (k : R.maximalCompact) :
    ∑ a, R.harishChandraPair.ad k (R.casimirLeft Y s a) ⊗ₜ[ℂ]
        R.harishChandraPair.ad k (R.casimirRight Y a) =
      ∑ a, R.casimirLeft Y s a ⊗ₜ[ℂ] R.casimirRight Y a := by
  let e : Fin N → R.complexLieAlgebra := fun j => (1 : ℂ) ⊗ₜ[ℝ] Y j
  let D : Fin N → Fin N → ℝ := fun i j => R.lieTraceForm (Y i) (R.maximalCompactAdjoint k (Y j))
  have hexp : ∀ j, R.harishChandraPair.ad k (R.casimirRight Y j) = ∑ i, (D i j : ℂ) • e i := by
    intro j
    simp only [harishChandraPair_ad, casimirRight, pairAdjoint_tmul]
    exact one_tmul_eq_sum hY _
  have hL : ∀ j, R.harishChandraPair.ad k (R.casimirLeft Y s j) =
      (s j : ℂ) • R.harishChandraPair.ad k (R.casimirRight Y j) := by
    intro j
    simp only [casimirLeft, casimirRight, map_smul]
  have hj : ∀ j, R.harishChandraPair.ad k (R.casimirLeft Y s j) ⊗ₜ[ℂ]
      R.harishChandraPair.ad k (R.casimirRight Y j) =
      ∑ i, ∑ l, ((s j * D i j * D l j : ℝ) : ℂ) • (e i ⊗ₜ[ℂ] e l) := by
    intro j
    rw [hL, hexp, Finset.smul_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
    congr 1
    push_cast
    ring
  have h1 : ∑ a, R.harishChandraPair.ad k (R.casimirLeft Y s a) ⊗ₜ[ℂ]
        R.harishChandraPair.ad k (R.casimirRight Y a) =
      ∑ i, ∑ l, ((∑ j, s j * D i j * D l j : ℝ) : ℂ) • (e i ⊗ₜ[ℂ] e l) := by
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_smul]
  have hcoef : ∀ i l, ((∑ j, s j * D i j * D l j : ℝ) : ℂ) • (e i ⊗ₜ[ℂ] e l) =
      if i = l then (s i : ℂ) • (e i ⊗ₜ[ℂ] e l) else 0 := by
    intro i l
    simp only [D]
    rw [sum_sign_mul_adjoint_coeff hY hs k]
    split_ifs <;> simp
  rw [h1]
  simp only [hcoef, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [casimirLeft, casimirRight, e, TensorProduct.smul_tmul']

end RealReductiveGroup

end Langlands.RealReductive
