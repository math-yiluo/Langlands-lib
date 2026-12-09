import Langlands.Representation.RealReductive.UnitaryCartan.WeylJacobianConjugation
import Langlands.Representation.RealReductive.UnitaryCartan.StableWeylIntegration
import Langlands.Representation.RealReductive.UnitaryTorusMass
import Mathlib.RingTheory.Complex

/-!
# The Weyl Jacobian on the diagonal torus

For regular angles `θ₀` (nonzero Vandermonde product), the Weyl Jacobian
`unitaryWeylJacobian ι n p (torusPoint θ₀) (torusPoint θ)` is `‖vandermonde ι n θ‖ ^ 2`
(`unitaryWeylJacobian_torusPoint`).
-/

namespace Langlands.RealReductive

noncomputable section

section Entrywise

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Entrywise multiplication `X ↦ (m_{i a b} X_{i a b})` on `ProductMatrices ι n`, as a real-linear
map. -/
def entrywiseMul (m : ι → Fin n → Fin n → ℂ) : ProductMatrices ι n →ₗ[ℝ] ProductMatrices ι n where
  toFun X := fun i => Matrix.of fun a b => m i a b * X i a b
  map_add' X Y := by
    funext i
    ext a b
    simp only [Pi.add_apply, Matrix.of_apply, Matrix.add_apply, mul_add]
  map_smul' r X := by
    funext i
    ext a b
    simp only [Pi.smul_apply, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply,
      Complex.real_smul]
    ring

omit [Fintype ι] in
theorem entrywiseMul_apply (m : ι → Fin n → Fin n → ℂ) (X : ProductMatrices ι n) (i : ι)
    (a b : Fin n) : entrywiseMul m X i a b = m i a b * X i a b := rfl

/-- The real determinant of entrywise multiplication is the product of the squared absolute
values of the multipliers. -/
theorem det_entrywiseMul (m : ι → Fin n → Fin n → ℂ) :
    LinearMap.det (entrywiseMul m) = ∏ i, ∏ a, ∏ b, Complex.normSq (m i a b) := by
  have h1 : ∀ z : ℂ, LinearMap.det (Algebra.lmul ℝ ℂ z) = Complex.normSq z :=
    fun z => by rw [← Algebra.norm_apply, Algebra.norm_complex_apply]
  let fb : ι → Fin n → Fin n → ℂ →ₗ[ℝ] ℂ := fun i a b => Algebra.lmul ℝ ℂ (m i a b)
  let fa : ι → Fin n → (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) := fun i a =>
    LinearMap.pi fun b => (fb i a b).comp (LinearMap.proj b)
  let fi : ι → (Fin n → Fin n → ℂ) →ₗ[ℝ] (Fin n → Fin n → ℂ) := fun i =>
    LinearMap.pi fun a => (fa i a).comp (LinearMap.proj a)
  let e : ProductMatrices ι n ≃ₗ[ℝ] (ι → Fin n → Fin n → ℂ) :=
    LinearEquiv.piCongrRight fun _ => (Matrix.ofLinearEquiv ℝ).symm
  have heq : (e : ProductMatrices ι n →ₗ[ℝ] (ι → Fin n → Fin n → ℂ)) ∘ₗ entrywiseMul m ∘ₗ
      (e.symm : (ι → Fin n → Fin n → ℂ) →ₗ[ℝ] ProductMatrices ι n) =
      LinearMap.pi fun i => (fi i).comp (LinearMap.proj i) := by
    apply LinearMap.ext
    intro X
    rfl
  rw [← LinearMap.det_conj (entrywiseMul m) e, heq, LinearMap.det_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [LinearMap.det_pi]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [LinearMap.det_pi]
  exact Finset.prod_congr rfl fun b _ => h1 _

end Entrywise

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p

/-- The diagonal part of a matrix tuple, as a real-linear map. -/
def diagonalPart : A →ₗ[ℝ] A where
  toFun X := fun i => Matrix.diagonal fun a => X i a a
  map_add' X Y := by
    funext i
    ext a b
    by_cases h : a = b <;> simp [h]
  map_smul' r X := by
    funext i
    ext a b
    by_cases h : a = b <;> simp [h]

omit [Fintype ι] in
theorem diagonalPart_apply (X : A) (i : ι) (a b : Fin n) :
    diagonalPart X i a b = if a = b then X i a a else 0 := by
  simp only [diagonalPart, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply]

omit [Fintype ι] in
theorem unitaryMatrices_torusPoint (θ : TorusAngles ι n) :
    unitaryMatrices ι n p (torusPoint ι n p θ) = angleMatrices ι n θ := rfl

omit [Fintype ι] in
theorem val_inv_torusPoint (θ : TorusAngles ι n) :
    ((((torusPoint ι n p θ : G) : Aˣ))⁻¹ : Aˣ).val = angleMatrices ι n (-θ) := by
  apply Units.inv_eq_of_mul_eq_one_right
  change angleMatrices ι n θ * angleMatrices ι n (-θ) = 1
  rw [← angleMatrices_add, add_neg_cancel, angleMatrices_zero]

omit [Fintype ι] in
/-- Torus points commute. -/
theorem torusPoint_mem_pointCentralizer (θ₀ θ : TorusAngles ι n) :
    torusPoint ι n p θ ∈ pointCentralizer ι n p (torusPoint ι n p θ₀) := by
  rw [mem_pointCentralizer_iff_commute]
  change angleMatrices ι n θ * angleMatrices ι n θ₀ = angleMatrices ι n θ₀ * angleMatrices ι n θ
  rw [← angleMatrices_add, ← angleMatrices_add, add_comm]

/-- The multipliers of `1 - Ad(t_θ⁻¹)` on the off-diagonal entries, completed by `1` on the
diagonal. -/
def torusTransverseMultiplier (θ : TorusAngles ι n) (i : ι) (a b : Fin n) : ℂ :=
  if a = b then 1 else 1 - circlePoint (-θ (i, a)) * circlePoint (θ (i, b))

omit [Fintype ι] in
theorem transverse_add_diagonalPart (θ : TorusAngles ι n) :
    unitTransverseMap ((torusPoint ι n p θ : G) : Aˣ) ∘ₗ (LinearMap.id - diagonalPart) +
        diagonalPart = entrywiseMul (torusTransverseMultiplier θ) := by
  apply LinearMap.ext
  intro X
  funext i
  ext a b
  have hinv := val_inv_torusPoint (p := p) θ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    unitTransverseMap_apply, entrywiseMul_apply, torusTransverseMultiplier]
  rw [hinv]
  change ((X - diagonalPart X) - angleMatrices ι n (-θ) * (X - diagonalPart X) *
      angleMatrices ι n θ + diagonalPart X) i a b = _
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Matrix.add_apply, Matrix.sub_apply,
    angleMatrices, Matrix.diagonal_mul, Matrix.mul_diagonal, diagonalPart_apply, Pi.neg_apply]
  split_ifs with h
  · subst h
    ring
  · ring

omit [Fintype ι] in
theorem normSq_torusTransverseMultiplier (θ : TorusAngles ι n) (i : ι) (a b : Fin n) :
    Complex.normSq (torusTransverseMultiplier θ i a b) =
      if a = b then 1 else Complex.normSq (circlePoint (θ (i, a)) - circlePoint (θ (i, b))) := by
  unfold torusTransverseMultiplier
  split_ifs with h
  · exact map_one _
  · have hc : circlePoint (θ (i, a)) * circlePoint (-θ (i, a)) = 1 := by
      rw [← circlePoint_add, add_neg_cancel, circlePoint_zero]
    have hn : Complex.normSq (circlePoint (θ (i, a))) = 1 := by
      have := congrArg Complex.normSq hc
      rw [map_mul, map_one, ← star_circlePoint, Complex.star_def, Complex.normSq_conj] at this
      nlinarith [Complex.normSq_nonneg (circlePoint (θ (i, a)))]
    have he : circlePoint (θ (i, a)) - circlePoint (θ (i, b)) =
        circlePoint (θ (i, a)) * (1 - circlePoint (-θ (i, a)) * circlePoint (θ (i, b))) := by
      linear_combination (circlePoint (θ (i, b))) * hc
    rw [he, map_mul, hn, one_mul]

omit [Fintype ι] in
/-- A product over ordered pairs of distinct indices of a symmetric function is the square of
the product over the increasing pairs. -/
theorem prod_ne_eq_sq_prod_lt (h : Fin n → Fin n → ℝ) (hs : ∀ a b, h a b = h b a) :
    ∏ a, ∏ b, (if a = b then 1 else h a b) = (∏ a, ∏ b, if a < b then h a b else 1) ^ 2 := by
  have hsplit : ∀ a b : Fin n, (if a = b then (1 : ℝ) else h a b) =
      (if a < b then h a b else 1) * (if b < a then h a b else 1) := by
    intro a b
    rcases lt_trichotomy a b with hab | hab | hab
    · simp [hab, hab.ne, not_lt.2 hab.le]
    · simp [hab]
    · simp [hab, hab.ne', not_lt.2 hab.le]
  simp only [hsplit, Finset.prod_mul_distrib]
  rw [sq]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  rw [hs]

/-- **The Weyl Jacobian on the torus.** For regular angles `θ₀`, the Weyl Jacobian of the torus
point `t_θ` relative to `t_{θ₀}` is `‖V(θ)‖ ^ 2`. -/
theorem unitaryWeylJacobian_torusPoint {θ₀ : TorusAngles ι n} (hθ₀ : vandermonde ι n θ₀ ≠ 0)
    (θ : TorusAngles ι n) :
    unitaryWeylJacobian ι n p (torusPoint ι n p θ₀) (torusPoint ι n p θ) =
      ‖vandermonde ι n θ‖ ^ 2 := by
  classical
  have hu := torusPoint_mem_pointCentralizer (p := p) θ₀ θ
  set K := commutantSubmodule (unitaryMatrices ι n p (torusPoint ι n p θ₀)) with hK
  have hsq := det_mapQ_transverse_sq hu
  have hqK : ∀ X, diagonalPart X ∈ K := by
    intro X
    rw [hK, mem_commutantSubmodule, unitaryMatrices_torusPoint]
    funext i
    simp only [Pi.mul_apply, diagonalPart, LinearMap.coe_mk, AddHom.coe_mk, angleMatrices,
      Matrix.diagonal_mul_diagonal, mul_comm]
  have hq : ∀ X ∈ K, diagonalPart X = X := by
    intro X hX
    rw [hK, mem_commutantSubmodule, unitaryMatrices_torusPoint] at hX
    funext i
    ext a b
    rw [diagonalPart_apply]
    split_ifs with h
    · rw [h]
    · exact (apply_eq_zero_of_commute_angleMatrices hθ₀ hX.symm i h).symm
  rw [det_mapQ_eq_det_add_proj K _ diagonalPart _ hqK hq, transverse_add_diagonalPart,
    det_entrywiseMul] at hsq
  simp only [normSq_torusTransverseMultiplier] at hsq
  have hV : ‖vandermonde ι n θ‖ ^ 2 = ∏ i, ∏ a : Fin n, ∏ b : Fin n,
      if a < b then Complex.normSq (circlePoint (θ (i, a)) - circlePoint (θ (i, b))) else 1 := by
    rw [Complex.sq_norm, vandermonde, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    split_ifs
    · rfl
    · exact map_one _
  have hprod : (∏ i, ∏ a : Fin n, ∏ b : Fin n, if a = b then (1 : ℝ) else
      Complex.normSq (circlePoint (θ (i, a)) - circlePoint (θ (i, b)))) =
        (‖vandermonde ι n θ‖ ^ 2) ^ 2 := by
    rw [hV, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => prod_ne_eq_sq_prod_lt _ fun a b => ?_
    rw [← Complex.normSq_neg, neg_sub]
  rw [hprod] at hsq
  unfold unitaryWeylJacobian
  simp only [le_comap_transverse hu, ↓reduceDIte]
  have h0 : 0 ≤ ‖vandermonde ι n θ‖ ^ 2 := by positivity
  rw [← abs_of_nonneg h0]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq

end

end Langlands.RealReductive
