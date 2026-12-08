import Langlands.Global.RankinSelberg.ComplexCompactSmoothDifferences
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCurve

/-!
# Right derivatives on the unitary group are bounded by compact right differences

Let `f` be a smooth function on `GL_n(ℂ)` whose restriction `φ` to the unitary group `U(n)`
satisfies `CompactProfileDifferenceBound J φ R`: every iterated right difference
`Δ_{k₁} ⋯ Δ_{k_j} φ` with `j ≤ J` is bounded by `R ∏ ‖kᵢ - 1‖`. Then for skew-Hermitian
`X₁, …, X_l` with `l ≤ J` the iterated right derivative `X₁ ⋯ X_l f` is bounded on `U(n)` by
`R ∏ ‖Xᵢ‖`. Each derivative is the limit of difference quotients along `t ↦ exp(tX)`, which stays
in `U(n)`, and `‖exp(tX) - 1‖ / |t| → ‖X‖`.
-/

noncomputable section

open Filter Topology
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.ComplexExceptional

open Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean (expCurve expCurve_zero
  hasDerivAt_apply_mul_expCurve hasDerivAt_mul_expCurve expCurve_mem_unitaryCompact
  iteratedRightDerivative contMDiff_iteratedRightDerivative)
open Global.RankinSelbergGlobal.ComplexCompactDifferences (displacementProduct)
open Global.RankinSelbergGlobal.ComplexCompactSmoothDifferences (compactFunctionDifference
  CompactProfileDifferenceBound)

variable {n : ℕ}

local notation "G" => Langlands.GeneralLinear n ℂ
local notation "K" => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The unitary matrix `exp(tX)` for a skew-Hermitian matrix `X`. -/
def unitaryExp {X : Mat} (hX : Xᴴ = -X) (t : ℝ) : K :=
  ⟨(expCurve ℂ X t : Mat), expCurve_mem_unitaryCompact hX t⟩

theorem toUnits_mul_unitaryExp {X : Mat} (hX : Xᴴ = -X) (x : K) (t : ℝ) :
    Unitary.toUnits (x * unitaryExp hX t) = Unitary.toUnits x * expCurve ℂ X t :=
  Units.ext rfl

theorem compactFunctionDifference_append_singleton (ks : List K) (k : K) (φ : K → ℂ) :
    compactFunctionDifference (ks ++ [k]) φ =
      compactFunctionDifference ks (fun x => φ (x * k) - φ x) := by
  simp only [compactFunctionDifference, List.foldr_append, List.foldr_cons, List.foldr_nil]

theorem compactFunctionDifference_smul (ks : List K) (c : ℝ) (φ : K → ℂ) :
    compactFunctionDifference ks (c • φ) = c • compactFunctionDifference ks φ := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    funext x
    change compactFunctionDifference ks (c • φ) (x * k) - compactFunctionDifference ks (c • φ) x =
      c • (compactFunctionDifference ks φ (x * k) - compactFunctionDifference ks φ x)
    rw [ih, Pi.smul_apply, Pi.smul_apply, smul_sub]

/-- Iterated differences commute with pointwise limits. -/
theorem tendsto_compactFunctionDifference {ι : Type} {l : Filter ι} (ks : List K)
    {ψ : ι → K → ℂ} {φ : K → ℂ} (h : ∀ y, Tendsto (fun i => ψ i y) l (𝓝 (φ y))) (x : K) :
    Tendsto (fun i => compactFunctionDifference ks (ψ i) x) l
      (𝓝 (compactFunctionDifference ks φ x)) := by
  induction ks generalizing x with
  | nil => exact h x
  | cons k ks ih => exact (ih (x * k)).sub (ih x)

theorem displacementProduct_append_singleton (ks : List K) (k : K) :
    displacementProduct (ks ++ [k]) = displacementProduct ks * ‖k.val - 1‖ := by
  simp only [displacementProduct, List.map_append, List.map_cons, List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one]

/-- `‖t⁻¹ (exp(tX) - 1)‖ → ‖X‖` as `t → 0`. -/
theorem tendsto_norm_slope_expCurve (X : Mat) :
    Tendsto (fun t : ℝ => ‖t⁻¹ • ((expCurve ℂ X t : Mat) - 1)‖) (𝓝[≠] 0) (𝓝 ‖X‖) := by
  have h := (hasDerivAt_mul_expCurve (1 : G) X 0).tendsto_slope_zero
  simp only [one_mul, zero_add, expCurve_zero, Units.val_one] at h
  exact h.norm

/-- Iterated right differences of the restriction to `U(n)` of an iterated derivative along
skew-Hermitian directions are bounded through the difference bound of the function. -/
theorem norm_compactFunctionDifference_iteratedRightDerivative_le {f : G → ℂ}
    (hf : ContMDiff (matrixModel ℂ n) 𝓘(ℝ, ℂ) ∞ f) {J : ℕ} {R : ℝ}
    (hR : CompactProfileDifferenceBound J (fun x : K => f (Unitary.toUnits x)) R) :
    ∀ Xs : List Mat, (∀ X ∈ Xs, Xᴴ = -X) → ∀ ks : List K, ks.length + Xs.length ≤ J →
      ∀ x : K, ‖compactFunctionDifference ks
          (fun y : K => iteratedRightDerivative ℂ Xs f (Unitary.toUnits y)) x‖ ≤
        R * (Xs.map fun X => ‖X‖).prod * displacementProduct ks
  | [], _, ks, hks, x => by
    have h := hR ks (by simpa using hks) x
    rw [List.map_nil, List.prod_nil, mul_one]
    exact h
  | X :: Xs, hX, ks, hks, x => by
    have hXs : ∀ Y ∈ Xs, Yᴴ = -Y := fun Y hY => hX Y (List.mem_cons_of_mem _ hY)
    have hX0 : Xᴴ = -X := hX X List.mem_cons_self
    set D := iteratedRightDerivative ℂ Xs f with hDdef
    have hD : ContMDiff (matrixModel ℂ n) 𝓘(ℝ, ℂ) ∞ D := contMDiff_iteratedRightDerivative hf Xs
    set P := (Xs.map fun X => ‖X‖).prod
    let ψ : ℝ → K → ℂ := fun t =>
      t⁻¹ • fun y => D (Unitary.toUnits (y * unitaryExp hX0 t)) - D (Unitary.toUnits y)
    have hlim : ∀ y : K, Tendsto (fun t => ψ t y) (𝓝[≠] 0)
        (𝓝 (iteratedRightDerivative ℂ (X :: Xs) f (Unitary.toUnits y))) := by
      intro y
      have h := hasDerivAt_apply_mul_expCurve hD (Unitary.toUnits y) X 0
      rw [expCurve_zero, mul_one] at h
      refine h.tendsto_slope_zero.congr fun t => ?_
      change t⁻¹ • (D (Unitary.toUnits y * expCurve ℂ X (0 + t)) -
          D (Unitary.toUnits y * expCurve ℂ X 0)) =
        t⁻¹ • (D (Unitary.toUnits (y * unitaryExp hX0 t)) - D (Unitary.toUnits y))
      rw [zero_add, expCurve_zero, mul_one, toUnits_mul_unitaryExp]
    have hconv := (tendsto_compactFunctionDifference ks hlim x).norm
    have hbound : ∀ t : ℝ, ‖compactFunctionDifference ks (ψ t) x‖ ≤
        R * P * displacementProduct ks * ‖t⁻¹ • ((expCurve ℂ X t : Mat) - 1)‖ := by
      intro t
      have hlen : (ks ++ [unitaryExp hX0 t]).length + Xs.length ≤ J := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hks ⊢
        omega
      have hrec := norm_compactFunctionDifference_iteratedRightDerivative_le hf hR Xs hXs
        (ks ++ [unitaryExp hX0 t]) hlen x
      rw [displacementProduct_append_singleton, compactFunctionDifference_append_singleton] at hrec
      change ‖compactFunctionDifference ks (t⁻¹ • fun y => D (Unitary.toUnits (y * unitaryExp hX0 t)) -
        D (Unitary.toUnits y)) x‖ ≤ _
      rw [compactFunctionDifference_smul, Pi.smul_apply, norm_smul, norm_smul]
      have hu : ‖(unitaryExp hX0 t).val - 1‖ = ‖(expCurve ℂ X t : Mat) - 1‖ := rfl
      rw [hu] at hrec
      calc ‖t⁻¹‖ * ‖compactFunctionDifference ks
            (fun y => D (Unitary.toUnits (y * unitaryExp hX0 t)) - D (Unitary.toUnits y)) x‖
          ≤ ‖t⁻¹‖ * (R * P * (displacementProduct ks * ‖(expCurve ℂ X t : Mat) - 1‖)) :=
            mul_le_mul_of_nonneg_left hrec (norm_nonneg _)
        _ = R * P * displacementProduct ks * (‖t⁻¹‖ * ‖(expCurve ℂ X t : Mat) - 1‖) := by ring
    have hlimR : Tendsto (fun t : ℝ => R * P * displacementProduct ks *
        ‖t⁻¹ • ((expCurve ℂ X t : Mat) - 1)‖) (𝓝[≠] 0)
        (𝓝 (R * P * displacementProduct ks * ‖X‖)) :=
      tendsto_const_nhds.mul (tendsto_norm_slope_expCurve X)
    have hle := le_of_tendsto_of_tendsto' hconv hlimR hbound
    calc _ ≤ R * P * displacementProduct ks * ‖X‖ := hle
      _ = R * ((X :: Xs).map fun X => ‖X‖).prod * displacementProduct ks := by
        simp only [List.map_cons, List.prod_cons, P]
        ring

/-- **Derivatives from differences.** If the restriction to `U(n)` of a smooth function `f` has
iterated right differences of order at most `J` bounded by `R ∏ ‖kᵢ - 1‖`, then every iterated
right derivative of `f` along at most `J` skew-Hermitian directions `X₁, …, X_l` is bounded on
`U(n)` by `R ∏ ‖Xᵢ‖`. -/
theorem norm_iteratedRightDerivative_le_of_differenceBound {f : G → ℂ}
    (hf : ContMDiff (matrixModel ℂ n) 𝓘(ℝ, ℂ) ∞ f) {J : ℕ} {R : ℝ}
    (hR : CompactProfileDifferenceBound J (fun x : K => f (Unitary.toUnits x)) R)
    {Xs : List Mat} (hXs : ∀ X ∈ Xs, Xᴴ = -X) (hlen : Xs.length ≤ J) (x : K) :
    ‖iteratedRightDerivative ℂ Xs f (Unitary.toUnits x)‖ ≤ R * (Xs.map fun X => ‖X‖).prod := by
  have h := norm_compactFunctionDifference_iteratedRightDerivative_le hf hR Xs hXs []
    (by simpa using hlen) x
  simp only [displacementProduct, List.map_nil, List.prod_nil, mul_one] at h
  exact h

end Langlands.KazhdanPatterson.ComplexExceptional
