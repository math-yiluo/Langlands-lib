import Langlands.Analysis.AssociativeCommutatorProduct
import Langlands.Analysis.SmoothComplexGermDerivatives
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomial differential operators on smooth coordinate germs

Coordinate derivatives commute. The commutator of the coordinate
Laplacian with multiplication by a coordinate is twice its derivative.
-/

open Function
open scoped BigOperators Classical ContDiff Nat

namespace Langlands.Analysis

noncomputable section

variable {σ : Type*} [Fintype σ]

local notation "Coordinates" => σ → ℝ
local notation "Operators" x => Module.End ℂ (SmoothComplexGerm x)

private theorem contDiff_coordinate (j : σ) :
    ContDiff ℝ ∞ (fun y : Coordinates => (y j : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : σ => ℝ) j)

/-- The coordinate as a smooth germ at `x`. -/
def coordinateGerm (x : Coordinates) (j : σ) : SmoothComplexGerm x :=
  SmoothComplexGerm.ofFun (contDiff_coordinate j).contDiffAt

/-- The constant-coefficient derivative in a coordinate direction. -/
def coordinateGermDerivative (x : Coordinates) (j : σ) : Operators x :=
  (SmoothComplexGerm.directionalDerivative x (Pi.single j 1)).toLinearMap

/-- The sum of the coordinate second derivatives on smooth germs. -/
def coordinateGermLaplacian (x : Coordinates) : Operators x :=
  ∑ j : σ, coordinateGermDerivative x j ^ 2

private theorem coordinateGermDerivative_coordinateGerm (x : Coordinates) (i j : σ) :
    coordinateGermDerivative x i (coordinateGerm x j) = if i = j then 1 else 0 := by
  let e : Coordinates →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  let f (y : Coordinates) := (y j : ℂ)
  have h (y : Coordinates) : fderiv ℝ f y (Pi.single i 1) = if i = j then 1 else 0 := by
    change fderiv ℝ e y (Pi.single i 1) = _
    rw [e.fderiv]
    by_cases hij : i = j <;> simp [e, hij, eq_comm]
  change SmoothComplexGerm.directionalDerivative x (Pi.single i 1)
    (SmoothComplexGerm.ofFun (contDiff_coordinate j).contDiffAt) = _
  rw [SmoothComplexGerm.directionalDerivative_ofFun]
  have he := (SmoothComplexGerm.ofFun_eq_iff (x := x)
    (SmoothComplexGerm.contDiffAt_directionalDerivative (contDiff_coordinate j).contDiffAt
      (Pi.single i 1))
    (contDiffAt_const (c := (if i = j then (1 : ℂ) else 0)))).mpr
      (Filter.Eventually.of_forall h)
  rw [he, SmoothComplexGerm.ofFun_const]
  split <;> simp

theorem commute_coordinateGermDerivative (x : Coordinates) (i j : σ) :
    Commute (coordinateGermDerivative x i) (coordinateGermDerivative x j) :=
  SmoothComplexGerm.commute_directionalDerivative _ _

private theorem coordinateGermDerivative_mul_left (x : Coordinates) (i j : σ) :
    let D := coordinateGermDerivative x i
    let M := LinearMap.mulLeft ℂ (coordinateGerm x j)
    D * M - M * D = if i = j then 1 else 0 := by
  let D := coordinateGermDerivative x i
  let M := LinearMap.mulLeft ℂ (coordinateGerm x j)
  apply LinearMap.ext
  intro u
  have h : D (coordinateGerm x j * u) =
      coordinateGerm x j * D u + u * D (coordinateGerm x j) :=
    (SmoothComplexGerm.directionalDerivative x (Pi.single i 1)).leibniz _ _
  change D (coordinateGerm x j * u) - coordinateGerm x j * D u =
    (if i = j then (1 : Operators x) else 0) u
  rw [h]
  change coordinateGerm x j * D u + u * coordinateGermDerivative x i (coordinateGerm x j) -
    coordinateGerm x j * D u = _
  rw [coordinateGermDerivative_coordinateGerm]
  split <;> simp

private theorem coordinateGermDerivative_sq_mul_left (x : Coordinates) (i j : σ) :
    let D := coordinateGermDerivative x i
    let M := LinearMap.mulLeft ℂ (coordinateGerm x j)
    D ^ 2 * M - M * D ^ 2 = if i = j then (2 : ℂ) • D else 0 := by
  let D := coordinateGermDerivative x i
  let M := LinearMap.mulLeft ℂ (coordinateGerm x j)
  change D ^ 2 * M - M * D ^ 2 = if i = j then (2 : ℂ) • D else 0
  calc
    _ = D * (D * M - M * D) + (D * M - M * D) * D := by
      simp only [pow_two, mul_sub, sub_mul, mul_assoc]
      abel
    _ = _ := by
      rw [coordinateGermDerivative_mul_left x i j]
      split <;> simp [two_smul]

/-- Commuting the coordinate Laplacian with multiplication by the
`j`-th coordinate gives twice the derivative in the `j`-th direction. -/
theorem coordinateGermLaplacian_commutator_coordinate (x : Coordinates) (j : σ) :
    associativeCommutator (R := ℂ) (coordinateGermLaplacian x)
      (LinearMap.mulLeft ℂ (coordinateGerm x j)) =
      (2 : ℂ) • coordinateGermDerivative x j := by
  rw [associativeCommutator_apply, coordinateGermLaplacian, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp_rw [coordinateGermDerivative_sq_mul_left]
  simp

private theorem coordinateGermLaplacian_commutator_derivative (x : Coordinates) (j : σ) :
    associativeCommutator (R := ℂ) (coordinateGermLaplacian x) (coordinateGermDerivative x j) = 0 := by
  rw [associativeCommutator_apply, coordinateGermLaplacian, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun i _ =>
    sub_eq_zero.mpr ((commute_coordinateGermDerivative x i j).pow_left 2).eq

/-- Substitute the commuting coordinate derivatives for the formal variables. -/
def coordinateGermDifferential (x : Coordinates) : MvPolynomial σ ℂ →ₐ[ℂ] Operators x := by
  let S := Algebra.adjoin ℂ (Set.range (coordinateGermDerivative x))
  letI : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact commute_coordinateGermDerivative x i j)
  letI : CommSemiring S := { toSemiring := inferInstance, mul_comm := mul_comm' }
  exact S.val.comp (MvPolynomial.aeval (fun j => ⟨coordinateGermDerivative x j,
    Algebra.subset_adjoin ⟨j, rfl⟩⟩ : σ → S))

@[simp]
theorem coordinateGermDifferential_X (x : Coordinates) (j : σ) :
    coordinateGermDifferential x (MvPolynomial.X j) = coordinateGermDerivative x j := by
  simp [coordinateGermDifferential]

/-- Interpret a polynomial in the coordinates as a multiplication operator. -/
def coordinateGermMultiplication (x : Coordinates) : MvPolynomial σ ℂ →ₐ[ℂ] Operators x :=
  (Algebra.lmul ℂ (SmoothComplexGerm x)).comp (MvPolynomial.aeval (coordinateGerm x))

@[simp]
theorem coordinateGermMultiplication_X (x : Coordinates) (j : σ) :
    coordinateGermMultiplication x (MvPolynomial.X j) = LinearMap.mulLeft ℂ (coordinateGerm x j) := by
  simp only [coordinateGermMultiplication, AlgHom.comp_apply, MvPolynomial.aeval_X]
  rfl

private theorem list_prod_map_two_smul (x : Coordinates) (s : List σ) :
    (s.map (fun j => (2 : ℂ) • coordinateGermDerivative x j)).prod =
      (2 : ℂ) ^ s.length • (s.map (coordinateGermDerivative x)).prod := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, smul_mul_smul_comm, pow_succ']

/-- On a product of coordinate variables, iterating the Laplacian
commutator once per factor gives its constant-coefficient differential
operator multiplied by `2^d d!`. -/
theorem coordinateGermLaplacian_commutator_prod_X (x : Coordinates) (s : List σ) :
    let δ := associativeCommutator (R := ℂ) (coordinateGermLaplacian x)
    (δ ^ s.length) (coordinateGermMultiplication x (s.map MvPolynomial.X).prod) =
      ((s.length ! : ℂ) * 2 ^ s.length) •
        coordinateGermDifferential x (s.map MvPolynomial.X).prod := by
  let δ := associativeCommutator (R := ℂ) (coordinateGermLaplacian x)
  let M (j : σ) := LinearMap.mulLeft ℂ (coordinateGerm x j)
  have hM (j : σ) : (δ ^ 2) (M j) = 0 := by
    rw [pow_two, Module.End.mul_apply, show δ (M j) = (2 : ℂ) • coordinateGermDerivative x j from
      coordinateGermLaplacian_commutator_coordinate x j, map_smul]
    exact smul_eq_zero_of_right _ (coordinateGermLaplacian_commutator_derivative x j)
  have h := (associativeCommutator_pow_list_prod (R := ℂ) (coordinateGermLaplacian x)
    (s.map M) (by
      rintro _ hm
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
      exact hM j)).1
  change (δ ^ (s.map M).length) (s.map M).prod =
    (s.map M).length ! • ((s.map M).map δ).prod at h
  simp only [List.length_map, List.map_map] at h
  simp_rw [show δ ∘ M = fun j => (2 : ℂ) • coordinateGermDerivative x j from
    funext (coordinateGermLaplacian_commutator_coordinate x)] at h
  rw [list_prod_map_two_smul] at h
  change (δ ^ s.length) (coordinateGermMultiplication x (s.map MvPolynomial.X).prod) = _
  simp only [map_list_prod, List.map_map, comp_def, coordinateGermMultiplication_X,
    coordinateGermDifferential_X]
  exact h.trans (by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul])

end

end Langlands.Analysis
