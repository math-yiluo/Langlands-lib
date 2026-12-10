import Langlands.Representation.RealReductive.DiracInequalityStatement
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Proof of Parthasarathy's Dirac inequality

`diracInequality` proves `DiracInequalityStatement`. Every operator on `V ⊗ ℂᴺ` that
occurs is a sum of operators `T ⊗ M` (`DiracProof.tensorOp`), which compose factorwise. The
square of the Dirac operator is symmetrized in the two summation indices. The Clifford
relations turn the antisymmetric part into `∑ π[x_a, x_b] ⊗ γ_a γ_b` and the diagonal part
into `-π(∑ x_a²) ⊗ 1`. Since `[x_a, x_b] ∈ 𝔨`, the first term equals the cross term
`-2 ∑_i π(y_i) ⊗ σ(y_i)` of `Ω_𝔨Δ`, by invariance and symmetry of `B`. The inequality follows
because `D` is symmetric for the tensor product inner product.
-/

noncomputable section

namespace Langlands.RealReductive.Dirac

open Finset
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false

universe u₀ v₀

namespace DiracProof

variable {V : Type v₀} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {N : ℕ}

/-- The operator `T ⊗ M` on `V ⊗ ℂᴺ = (Fin N → V)`. -/
def tensorOp (T : Module.End ℂ V) (M : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → V) :
    Fin N → V :=
  fun i => ∑ k, M i k • T (w k)

theorem tensorOp_add_left (T T' : Module.End ℂ V) (M : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin N → V) : tensorOp (T + T') M w = tensorOp T M w + tensorOp T' M w := by
  ext i
  simp [tensorOp, sum_add_distrib, smul_add]

theorem tensorOp_sub_left (T T' : Module.End ℂ V) (M : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin N → V) : tensorOp (T - T') M w = tensorOp T M w - tensorOp T' M w := by
  ext i
  simp [tensorOp, sum_sub_distrib, smul_sub]

theorem tensorOp_smul_left (c : ℂ) (T : Module.End ℂ V) (M : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin N → V) : tensorOp (c • T) M w = c • tensorOp T M w := by
  ext i
  simp [tensorOp, smul_sum, smul_smul, mul_comm]

theorem tensorOp_sum_left {ι : Type*} (s : Finset ι) (T : ι → Module.End ℂ V)
    (M : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → V) :
    tensorOp (∑ j ∈ s, T j) M w = ∑ j ∈ s, tensorOp (T j) M w := by
  ext i
  simp only [tensorOp, LinearMap.sum_apply, Finset.sum_apply, smul_sum]
  rw [sum_comm]

theorem tensorOp_add_right (T : Module.End ℂ V) (M M' : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin N → V) : tensorOp T (M + M') w = tensorOp T M w + tensorOp T M' w := by
  ext i
  simp [tensorOp, add_smul, sum_add_distrib]

theorem tensorOp_neg_right (T : Module.End ℂ V) (M : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin N → V) : tensorOp T (-M) w = -tensorOp T M w := by
  ext i
  simp [tensorOp, neg_smul, sum_neg_distrib]

theorem tensorOp_smul_right (c : ℂ) (T : Module.End ℂ V) (M : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin N → V) : tensorOp T (c • M) w = c • tensorOp T M w := by
  ext i
  simp [tensorOp, smul_sum, smul_smul]

theorem tensorOp_sum_right {ι : Type*} (s : Finset ι) (T : Module.End ℂ V)
    (M : ι → Matrix (Fin N) (Fin N) ℂ) (w : Fin N → V) :
    tensorOp T (∑ j ∈ s, M j) w = ∑ j ∈ s, tensorOp T (M j) w := by
  ext i
  simp only [tensorOp, Matrix.sum_apply, sum_smul, Finset.sum_apply]
  rw [sum_comm]

theorem tensorOp_add_vec (T : Module.End ℂ V) (M : Matrix (Fin N) (Fin N) ℂ)
    (w w' : Fin N → V) : tensorOp T M (w + w') = tensorOp T M w + tensorOp T M w' := by
  ext i
  simp [tensorOp, smul_add, sum_add_distrib]

theorem tensorOp_sum_vec {ι : Type*} (s : Finset ι) (T : Module.End ℂ V)
    (M : Matrix (Fin N) (Fin N) ℂ) (w : ι → Fin N → V) :
    tensorOp T M (∑ j ∈ s, w j) = ∑ j ∈ s, tensorOp T M (w j) := by
  ext i
  simp only [tensorOp, Finset.sum_apply, map_sum, smul_sum]
  rw [sum_comm]

theorem tensorOp_tensorOp (T T' : Module.End ℂ V) (M M' : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin N → V) : tensorOp T M (tensorOp T' M' w) = tensorOp (T * T') (M * M') w := by
  ext i
  simp only [tensorOp, map_sum, map_smul, smul_sum, smul_smul, Matrix.mul_apply, sum_smul,
    Module.End.mul_apply]
  rw [sum_comm]

theorem leftTensor_eq (T : Module.End ℂ V) (w : Fin N → V) :
    leftTensor T w = tensorOp T 1 w := by
  ext i
  simp [leftTensor, tensorOp, Matrix.one_apply]

theorem rightTensor_eq (M : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → V) :
    rightTensor M w = tensorOp 1 M w := by
  ext i
  simp [rightTensor, tensorOp]

theorem leftTensor_rightTensor (T : Module.End ℂ V) (M : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin N → V) : leftTensor T (rightTensor M w) = tensorOp T M w := by
  ext i
  simp [leftTensor, rightTensor, tensorOp, map_sum, map_smul]

/-- `T ⊗ M` is symmetric for the tensor product inner product when `T` and `M` are both
skew-Hermitian. -/
theorem tensorInner_tensorOp (T : Module.End ℂ V) (M : Matrix (Fin N) (Fin N) ℂ)
    (hT : ∀ v w : V, ⟪T v, w⟫_ℂ = -⟪v, T w⟫_ℂ) (hM : M.conjTranspose = -M)
    (u w : Fin N → V) :
    tensorInner (tensorOp T M u) w = tensorInner u (tensorOp T M w) := by
  have hMs : ∀ i k, starRingEnd ℂ (M i k) = -M k i := by
    intro i k
    have := congrFun (congrFun hM k) i
    simpa [Matrix.conjTranspose_apply] using this
  simp only [tensorInner, tensorOp, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    hMs, hT]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

end DiracProof

open DiracProof

variable {𝔤 : Type u₀} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
variable {V : Type v₀} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem IsSkewRepresentation.map_zero {π : 𝔤 → Module.End ℂ V} (hπ : IsSkewRepresentation π) :
    π 0 = 0 := by
  have := hπ.map_smul 0 0
  simpa using this

theorem IsSkewRepresentation.map_sum_smul {π : 𝔤 → Module.End ℂ V}
    (hπ : IsSkewRepresentation π) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (z : ι → 𝔤) :
    π (∑ i ∈ s, c i • z i) = ∑ i ∈ s, (c i : ℂ) • π (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hπ.map_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, hπ.map_add, hπ.map_smul, ih]

/-- An element of `𝔨 = span y` is `-∑_i B(Z, y_i) y_i`. -/
theorem IsCartanFrame.eq_of_mem_span_k {m l : ℕ} {B : LinearMap.BilinForm ℝ 𝔤}
    {x : Fin m → 𝔤} {y : Fin l → 𝔤} (hB : IsCartanFrame B x y) {Z : 𝔤}
    (hZ : Z ∈ Submodule.span ℝ (Set.range y)) :
    Z = ∑ i, (-B Z (y i)) • y i := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hZ
  apply sum_congr rfl
  intro j _
  congr 1
  simp [LinearMap.sum_apply, hB.orthonormal_k]

/-- The formula for `D²`. -/
theorem dirac_sq {m l N : ℕ} {B : LinearMap.BilinForm ℝ 𝔤} {x : Fin m → 𝔤} {y : Fin l → 𝔤}
    {π : 𝔤 → Module.End ℂ V} {γ : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hB : IsCartanFrame B x y) (hπ : IsSkewRepresentation π) (hγ : IsCliffordFamily γ)
    (w : Fin N → V) :
    diracOperator π x γ (diracOperator π x γ w) =
      -leftTensor (casimirOperator π x y) w + diagonalCasimir B π x y γ w -
        rightTensor (spinCasimir B x y γ) w := by
  set σ : Fin l → Matrix (Fin N) (Fin N) ℂ := fun i => spinMatrix B x γ (y i) with hσdef
  set G : Fin m → Fin m → Fin N → V :=
    fun a b => tensorOp (π (x a) * π (x b)) (γ a * γ b) w with hG
  set Q : Fin N → V := ∑ a, tensorOp (π (x a) * π (x a)) 1 w with hQ
  set Qk : Fin N → V := ∑ i, tensorOp (π (y i) * π (y i)) 1 w with hQk
  set X : Fin N → V := ∑ i, tensorOp (π (y i)) (σ i) w with hX
  set Sk : Fin N → V := ∑ i, tensorOp 1 (σ i * σ i) w with hSk
  -- `β a b i = B([x_a, x_b], y_i)`
  set β : Fin m → Fin m → Fin l → ℂ := fun a b i => ((B ⁅x a, x b⁆ (y i) : ℝ) : ℂ) with hβ
  have hβswap : ∀ a b i, β b a i = -β a b i := by
    intro a b i
    simp only [β]
    rw [← lie_skew (x a) (x b), map_neg, LinearMap.neg_apply]
    push_cast
    ring
  -- `D² = ∑_{a,b} G a b`
  have hD : ∀ u : Fin N → V, diracOperator π x γ u = ∑ a, tensorOp (π (x a)) (γ a) u := by
    intro u
    simp only [diracOperator, leftTensor_rightTensor]
  have h1 : diracOperator π x γ (diracOperator π x γ w) = ∑ a, ∑ b, G a b := by
    rw [hD, hD]
    apply sum_congr rfl
    intro a _
    rw [tensorOp_sum_vec]
    apply sum_congr rfl
    intro b _
    rw [tensorOp_tensorOp]
  -- the Clifford relation
  have hcl : ∀ a b, γ b * γ a = (if a = b then (-2 : ℂ) else 0) • 1 - γ a * γ b := by
    intro a b
    have := hγ.anticomm a b
    rw [← this]
    abel
  -- `π[x_a, x_b] = -∑_i B([x_a, x_b], y_i) π(y_i)`
  have hbr : ∀ a b, π (x a) * π (x b) - π (x b) * π (x a) =
      ∑ i, (-β a b i) • π (y i) := by
    intro a b
    rw [← hπ.map_lie]
    conv_lhs => rw [hB.eq_of_mem_span_k (hB.bracket_pp a b)]
    rw [hπ.map_sum_smul]
    apply sum_congr rfl
    intro i _
    simp [β]
  -- symmetrization of `∑ G`
  have hpair : ∀ a b, G a b + G b a =
      ∑ i, (-β a b i) • tensorOp (π (y i)) (γ a * γ b) w +
        (if a = b then (-2 : ℂ) else 0) • tensorOp (π (x b) * π (x a)) 1 w := by
    intro a b
    have hsum : ∑ i, (-β a b i) • tensorOp (π (y i)) (γ a * γ b) w =
        tensorOp (π (x a) * π (x b)) (γ a * γ b) w -
          tensorOp (π (x b) * π (x a)) (γ a * γ b) w := by
      rw [← tensorOp_sub_left, hbr, tensorOp_sum_left]
      simp only [tensorOp_smul_left]
    simp only [G]
    rw [hcl a b, sub_eq_add_neg, tensorOp_add_right, tensorOp_smul_right, tensorOp_neg_right,
      hsum]
    abel
  have hdiag : ∑ a, ∑ b, (if a = b then (-2 : ℂ) else 0) • tensorOp (π (x b) * π (x a)) 1 w =
      (-2 : ℂ) • Q := by
    simp only [Q, smul_sum]
    apply sum_congr rfl
    intro a _
    rw [sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  -- the cross term
  have hXexp : (-4 : ℂ) • X = ∑ a, ∑ b, ∑ i, (-β a b i) • tensorOp (π (y i)) (γ a * γ b) w := by
    have e1 : X = ∑ i, (-(1 / 4 : ℂ)) • ∑ a, ∑ b,
        ((B ⁅y i, x a⁆ (x b) : ℝ) : ℂ) • tensorOp (π (y i)) (γ b * γ a) w := by
      simp only [X, σ, spinMatrix, tensorOp_smul_right, tensorOp_sum_right]
    have e2 : ∀ i a b, ((B ⁅y i, x a⁆ (x b) : ℝ) : ℂ) = β a b i := by
      intro i a b
      simp only [β]
      rw [hB.invariant, hB.symm]
    have e3 : ∀ i, (-4 : ℂ) • ((-(1 / 4 : ℂ)) • ∑ a, ∑ b,
        ((B ⁅y i, x a⁆ (x b) : ℝ) : ℂ) • tensorOp (π (y i)) (γ b * γ a) w) =
        ∑ a, ∑ b, (-β a b i) • tensorOp (π (y i)) (γ a * γ b) w := by
      intro i
      rw [smul_smul, show (-4 : ℂ) * (-(1 / 4)) = 1 by norm_num, one_smul]
      simp only [e2]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      rw [hβswap]
    rw [e1, smul_sum, sum_congr rfl (fun i _ => e3 i)]
    calc ∑ i, ∑ a, ∑ b, (-β a b i) • tensorOp (π (y i)) (γ a * γ b) w
        = ∑ a, ∑ i, ∑ b, (-β a b i) • tensorOp (π (y i)) (γ a * γ b) w := sum_comm
      _ = ∑ a, ∑ b, ∑ i, (-β a b i) • tensorOp (π (y i)) (γ a * γ b) w := by
        apply sum_congr rfl
        intro a _
        exact sum_comm
  have h2 : (2 : ℂ) • ∑ a, ∑ b, G a b = (-4 : ℂ) • X + (-2 : ℂ) • Q := by
    have hswap : ∑ a, ∑ b, G a b = ∑ a, ∑ b, G b a := sum_comm
    rw [two_smul]
    conv_lhs => arg 2; rw [hswap]
    rw [← sum_add_distrib]
    simp only [← sum_add_distrib, hpair]
    simp only [sum_add_distrib]
    rw [hdiag, hXexp]
  have hLHS : ∑ a, ∑ b, G a b = (-2 : ℂ) • X - Q := by
    have h3 : (2 : ℂ) • ∑ a, ∑ b, G a b = (2 : ℂ) • ((-2 : ℂ) • X - Q) := by
      rw [h2, smul_sub, smul_smul]
      norm_num
      abel
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h3
  -- the right-hand side
  have hL : leftTensor (casimirOperator π x y) w = Q - Qk := by
    rw [leftTensor_eq]
    simp only [casimirOperator, tensorOp_sub_left, tensorOp_sum_left, Q, Qk]
  have hR : rightTensor (spinCasimir B x y γ) w = -Sk := by
    rw [rightTensor_eq]
    simp only [spinCasimir, tensorOp_neg_right, tensorOp_sum_right, Sk, σ]
  have hΔ : diagonalCasimir B π x y γ w = -(Qk + ((2 : ℂ) • X) + Sk) := by
    simp only [diagonalCasimir, leftTensor_eq, rightTensor_eq, tensorOp_add_vec,
      tensorOp_tensorOp, mul_one, one_mul]
    rw [two_smul]
    simp only [Qk, X, Sk, σ, sum_add_distrib]
    abel
  rw [h1, hLHS, hL, hR, hΔ]
  rw [two_smul, neg_smul, two_smul]
  abel

theorem tensorInner_sum_left {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin N → V)
    (w : Fin N → V) : tensorInner (∑ a ∈ s, f a) w = ∑ a ∈ s, tensorInner (f a) w := by
  simp only [tensorInner, Finset.sum_apply, sum_inner]
  exact sum_comm

theorem tensorInner_sum_right {N : ℕ} {ι : Type*} (s : Finset ι) (u : Fin N → V)
    (f : ι → Fin N → V) : tensorInner u (∑ a ∈ s, f a) = ∑ a ∈ s, tensorInner u (f a) := by
  simp only [tensorInner, Finset.sum_apply, inner_sum]
  exact sum_comm

/-- The Dirac operator is symmetric for the tensor product inner product. -/
theorem tensorInner_diracOperator {m N : ℕ} {x : Fin m → 𝔤} {π : 𝔤 → Module.End ℂ V}
    {γ : Fin m → Matrix (Fin N) (Fin N) ℂ} (hπ : IsSkewRepresentation π)
    (hγ : IsCliffordFamily γ) (u w : Fin N → V) :
    tensorInner (diracOperator π x γ u) w = tensorInner u (diracOperator π x γ w) := by
  have hD : ∀ u : Fin N → V, diracOperator π x γ u = ∑ a, tensorOp (π (x a)) (γ a) u := by
    intro u
    simp only [diracOperator, leftTensor_rightTensor]
  rw [hD, hD, tensorInner_sum_left, tensorInner_sum_right]
  apply sum_congr rfl
  intro a _
  exact tensorInner_tensorOp _ _ (hπ.skew (x a)) (hγ.skew a) u w

end Langlands.RealReductive.Dirac

namespace Langlands.RealReductive.Dirac

open Finset
open scoped InnerProductSpace

/-- Proof of `DiracInequalityStatement`. -/
theorem diracInequality.{u, v} : DiracInequalityStatement.{u, v} := by
  intro 𝔤 _ _ V _ _ m l N B x y π γ hB hπ hγ
  refine ⟨fun w => dirac_sq hB hπ hγ w, fun w => ?_⟩
  have h := dirac_sq hB hπ hγ w
  have e : diagonalCasimir B π x y γ w - leftTensor (casimirOperator π x y) w -
      rightTensor (spinCasimir B x y γ) w = diracOperator π x γ (diracOperator π x γ w) := by
    rw [h]
    abel
  rw [e, tensorInner_diracOperator hπ hγ]
  simp only [tensorInner, Complex.re_sum]
  apply sum_nonneg
  intro i _
  have := inner_self_nonneg (𝕜 := ℂ) (x := diracOperator π x γ w i)
  simpa using this

end Langlands.RealReductive.Dirac
