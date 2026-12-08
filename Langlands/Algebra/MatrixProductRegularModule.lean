import Langlands.Algebra.MatrixModuleRank
import Langlands.Algebra.ProductFieldModuleTrace

/-!
# Recognizing the regular module of a product of split matrix algebras
-/

noncomputable section

open Module

namespace Langlands.Algebra

variable {k ι I V : Type*} [Field k] [DecidableEq ι]
  {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Algebra k (F i)]
  [Fintype I] [DecidableEq I] [AddCommGroup V] [Module k V]

local notation "M" i => Matrix I I (F i)
set_option quotPrecheck false in
local notation "B" => (∀ i, M i)

/-- The product of the scalar matrix algebra maps. -/
def matrixProductCenter : (∀ i, F i) →ₐ[k] B :=
  (_root_.Algebra.ofId (∀ i, F i) B).restrictScalars k

theorem matrixProductCenter_single (i : ι) (a : F i) :
    matrixProductCenter (k := k) (I := I) (Pi.single i a) =
      Pi.single i (algebraMap (F i) (M i) a) := by
  funext j
  change algebraMap (F j) (M j) ((Pi.single i a) j) =
    (Pi.single i (algebraMap (F i) (M i) a) : B) j
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

variable (ρ : (∀ i, Matrix I I (F i)) →ₐ[k] Module.End k V)

local notation "ρc" => ρ.comp matrixProductCenter
local notation "W" i => productFieldSummand ρc i

private theorem componentProject_mem (i : ι) (A : M i) (x : V) :
    ρ (Pi.single i A) x ∈ W i := by
  refine ⟨ρ (Pi.single i A) x, ?_⟩
  change ρ (matrixProductCenter (k := k) (Pi.single i (1 : F i))) (ρ (Pi.single i A) x) = _
  rw [matrixProductCenter_single, map_one, ← Module.End.mul_apply, ← map_mul,
    ← Pi.single_mul, one_mul]

private def componentProject (i : ι) (A : M i) : V →ₗ[k] W i :=
  (ρ (Pi.single i A)).codRestrict _ (componentProject_mem ρ i A)

private theorem componentProject_one (i : ι) (x : W i) :
    ρ (Pi.single i (1 : M i)) (x : V) = (x : V) := by
  obtain ⟨y, hy⟩ := x.property
  change ρ (matrixProductCenter (k := k) (Pi.single i (1 : F i))) y = (x : V) at hy
  rw [matrixProductCenter_single, map_one] at hy
  rw [← hy, ← Module.End.mul_apply, ← map_mul, ← Pi.single_mul, one_mul]

private def componentMatrixAction (i : ι) :
    letI := productFieldSummandModule ρc i
    (M i) →ₐ[F i] Module.End (F i) (W i) := by
  letI := productFieldSummandModule ρc i
  have hscalar (r : F i) (x : W i) :
      ((r • x : W i) : V) = ρ (Pi.single i (algebraMap (F i) (M i) r)) (x : V) := by
    change ρ (matrixProductCenter (k := k) (Pi.single i r)) (x : V) = _
    rw [matrixProductCenter_single]
  refine
    { toFun := fun A =>
        { toFun := fun x => componentProject ρ i A (x : V)
          map_add' := fun x y => map_add (componentProject ρ i A) (x : V) (y : V)
          map_smul' := fun r x => ?_ }
      map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ }
  · apply Subtype.ext
    change ρ (Pi.single i A) ((r • x : W i) : V) =
      ((r • componentProject ρ i A x : W i) : V)
    rw [hscalar, hscalar]
    change ρ (Pi.single i A) (ρ (Pi.single i (algebraMap (F i) (M i) r)) (x : V)) =
      ρ (Pi.single i (algebraMap (F i) (M i) r)) (ρ (Pi.single i A) (x : V))
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      ← Pi.single_mul, ← Pi.single_mul, _root_.Algebra.commutes]
  · ext x
    exact componentProject_one ρ i x
  · intro A C
    ext x
    change ρ (Pi.single i (A * C)) (x : V) = ρ (Pi.single i A) (ρ (Pi.single i C) (x : V))
    rw [← Module.End.mul_apply, ← map_mul, ← Pi.single_mul]
  · ext x
    change ρ (Pi.single i (0 : M i)) (x : V) = 0
    rw [Pi.single_zero, map_zero, LinearMap.zero_apply]
  · intro A C
    ext x
    change ρ (Pi.single i (A + C)) (x : V) =
      ρ (Pi.single i A) (x : V) + ρ (Pi.single i C) (x : V)
    rw [Pi.single_add, map_add, LinearMap.add_apply]
  · intro r
    ext x
    exact (hscalar r x).symm

private def summandCoordinates : V →ₗ[k] ∀ i : ι, W i :=
  LinearMap.pi fun i => componentProject ρ i 1

variable [Fintype ι]

set_option maxHeartbeats 600000 in
private def summandCoordinatesEquiv : V ≃ₗ[k] ∀ i : ι, W i := by
  let assemble : (∀ i : ι, W i) →ₗ[k] V :=
    ∑ i, (W i).subtype.comp (LinearMap.proj i)
  have hsum (x : ∀ i : ι, W i) : assemble x = ∑ i, (x i : V) := by
    simp only [assemble, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.subtype_apply]
  refine LinearEquiv.ofLinearMap (summandCoordinates ρ) assemble ?_ ?_
  · apply LinearMap.ext
    intro x
    funext i
    apply Subtype.ext
    change ρ (Pi.single i (1 : M i)) (assemble x) = x i
    rw [hsum, map_sum, Finset.sum_eq_single i]
    · exact componentProject_one ρ i (x i)
    · intro j _ hj
      have hzero : (Pi.single i (1 : M i) : B) * Pi.single j (1 : M j) = 0 := by
        funext q
        by_cases h : q = i
        · subst q
          rw [Pi.mul_apply, Pi.single_eq_of_ne hj.symm, mul_zero, Pi.zero_apply]
        · rw [Pi.mul_apply, Pi.single_eq_of_ne h, zero_mul, Pi.zero_apply]
      calc
        ρ (Pi.single i (1 : M i)) (x j : V) =
            ρ (Pi.single i (1 : M i)) (ρ (Pi.single j (1 : M j)) (x j : V)) :=
          congrArg (ρ (Pi.single i (1 : M i))) (componentProject_one ρ j (x j)).symm
        _ = 0 := by rw [← Module.End.mul_apply, ← map_mul, hzero, map_zero, LinearMap.zero_apply]
    · simp
  · apply LinearMap.ext
    intro x
    change assemble (summandCoordinates ρ x) = x
    rw [hsum]
    change (∑ i, ρ (Pi.single i (1 : M i)) x) = x
    have h : (∑ i, Pi.single i (1 : M i) : B) = 1 := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j, Pi.single_eq_same, Pi.one_apply]
      · intro i _ hi
        exact Pi.single_eq_of_ne hi.symm _
      · simp
    rw [← LinearMap.sum_apply, ← map_sum, h, map_one, Module.End.one_apply]

private theorem summandCoordinatesEquiv_action (a : B) (x : V) (i : ι) :
    letI := productFieldSummandModule ρc i
    (summandCoordinatesEquiv ρ (ρ a x)) i =
      componentMatrixAction ρ i (a i) ((summandCoordinatesEquiv ρ x) i) := by
  let := productFieldSummandModule ρc i
  apply Subtype.ext
  change ρ (Pi.single i (1 : M i)) (ρ a x) =
    ρ (Pi.single i (a i)) (ρ (Pi.single i (1 : M i)) x)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    ← Pi.single_mul_left, one_mul, ← Pi.single_mul, mul_one]

set_option maxHeartbeats 700000 in
/-- A representation with the regular dimensions on all central-idempotent summands
is isomorphic to the left regular module of the matrix product. -/
def matrixProductRegularEquiv [∀ i, CharZero (F i)] [Module.Finite k V] (i₀ : I)
    (h : ∀ i, productFieldSummandDim ρc i = finrank (F i) (M i)) :
    {e : B ≃ₗ[k] V // ∀ a x : B, e (a * x) = ρ a (e x)} := by
  let H (i : ι) :
      letI := productFieldSummandModule ρc i
      {e : (M i) ≃ₗ[F i] W i // ∀ a x : M i, e (a * x) = componentMatrixAction ρ i a (e x)} := by
    letI := productFieldSummandModule ρc i
    letI := productFieldSummand_isScalarTower ρc i
    letI : Module.Finite (F i) (W i) := Module.Finite.of_restrictScalars_finite k (F i) (W i)
    exact matrixEquivOfFinrankEq i₀ (_root_.Algebra.lmul (F i) (M i))
      (componentMatrixAction ρ i) (h i).symm
  let hj (i : ι) : (M i) ≃ₗ[k] W i := by
    letI := productFieldSummandModule ρc i
    letI := productFieldSummand_isScalarTower ρc i
    exact (H i).val.restrictScalars k
  let d := summandCoordinatesEquiv ρ
  let e := (LinearEquiv.piCongrRight hj).trans d.symm
  refine ⟨e, fun a x => ?_⟩
  apply d.injective
  funext i
  rw [summandCoordinatesEquiv_action]
  change (d (d.symm (fun j => hj j ((a * x) j)))) i =
    componentMatrixAction ρ i (a i) ((d (d.symm (fun j => hj j (x j)))) i)
  rw [d.apply_symm_apply, d.apply_symm_apply]
  exact (H i).property (a i) (x i)

end Langlands.Algebra
