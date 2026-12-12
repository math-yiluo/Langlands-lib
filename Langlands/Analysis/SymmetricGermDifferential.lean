import Langlands.Analysis.SmoothGeometricWord
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-! # Constant-coefficient differential operators on smooth germs -/

noncomputable section

open scoped ContDiff TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Analysis.SmoothCartesianGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Eℂ" => ℂ ⊗[ℝ] E
local notation "S" => SymmetricAlgebra ℂ (ℂ ⊗[ℝ] E)
local notation "symbol" => SymmetricAlgebra.ι ℂ (ℂ ⊗[ℝ] E)

/-- Interpret a symmetric polynomial in complexified directions as a
constant-coefficient differential operator on germs at `x`. -/
def symmetricDifferential (x : E) : S →ₐ[ℂ] Module.End ℂ (SmoothCartesianGerm x) := by
  let D : Eℂ →ₗ[ℂ] Module.End ℂ (SmoothCartesianGerm x) :=
    { toFun := fun v => (complexDirectional x v).toLinearMap
      map_add' := fun v w => by rw [map_add]; rfl
      map_smul' := fun c v => by rw [map_smul]; rfl }
  let C := Algebra.adjoin ℂ (Set.range D)
  letI : IsMulCommutative C := Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ _
    exact complexDirectional_commute x v w)
  letI : CommSemiring C := { toSemiring := inferInstance, mul_comm := mul_comm' }
  exact C.val.comp (SymmetricAlgebra.lift
    (D.codRestrict C.toSubmodule fun v => Algebra.subset_adjoin ⟨v, rfl⟩))

@[simp]
theorem symmetricDifferential_ι (x : E) (v : Eℂ) :
    symmetricDifferential x (symbol v) = (complexDirectional x v).toLinearMap := by
  simp [symmetricDifferential]
  rfl

@[simp]
theorem symmetricDifferential_word (x : E) {J : Type*} (d : J → Eℂ) (w : List J) :
    symmetricDifferential x (w.map (fun j => symbol (d j))).prod =
      complexDirectionalWord x d w := by
  induction w with
  | nil => simp [complexDirectionalWord]
  | cons j w ih =>
    simpa only [List.map_cons, List.prod_cons, map_mul, symmetricDifferential_ι,
      complexDirectionalWord] using
      congrArg ((complexDirectional x (d j)).toLinearMap * ·) ih

private theorem exists_symmetricDifferential_word_eval_mul (x : E)
    (w : List Eℂ) (r : SmoothCartesianGerm x) :
    ∃ q : S, ∀ g : SmoothCartesianGerm x,
      eval x (symmetricDifferential x (w.map symbol).prod (r * g)) =
        eval x (symmetricDifferential x q g) := by
  induction w generalizing r with
  | nil =>
    refine ⟨algebraMap ℂ S (eval x r), fun g => ?_⟩
    simp [Algebra.algebraMap_eq_smul_one, smul_eq_mul]
  | cons v w ih =>
    let D := complexDirectional x v
    obtain ⟨q₁, h₁⟩ := ih (D r)
    obtain ⟨q₂, h₂⟩ := ih r
    refine ⟨q₂ * symbol v + q₁, fun g => ?_⟩
    simp only [List.map_cons, List.prod_cons]
    rw [mul_comm (symbol v), map_mul (symmetricDifferential x), Module.End.mul_apply,
      symmetricDifferential_ι]
    change eval x (symmetricDifferential x (w.map symbol).prod (D (r * g))) = _
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, map_add, map_add, h₁, h₂]
    simp only [map_add, map_mul (symmetricDifferential x), LinearMap.add_apply,
      Module.End.mul_apply, symmetricDifferential_ι, D]
    rfl

/-- Applying a constant-coefficient operator to the product with a fixed
smooth germ and evaluating at the base point is still evaluation of a
constant-coefficient operator on the variable germ. -/
theorem exists_symmetricDifferential_eval_mul_left (x : E)
    (p : S) (r : SmoothCartesianGerm x) :
    ∃ q : S, ∀ g : SmoothCartesianGerm x,
      eval x (symmetricDifferential x p (r * g)) = eval x (symmetricDifferential x q g) := by
  have hadj : Algebra.adjoin ℂ (Set.range symbol) = ⊤ := by
    apply top_unique
    intro p hp
    clear hp
    induction p using SymmetricAlgebra.induction with
    | algebraMap c => exact Subalgebra.algebraMap_mem _ _
    | ι v => exact Algebra.subset_adjoin ⟨v, rfl⟩
    | mul p q hp hq => exact mul_mem hp hq
    | add p q hp hq => exact add_mem hp hq
  have hp : p ∈ Submodule.span ℂ (Submonoid.closure (Set.range symbol) : Set S) := by
    rw [← Algebra.adjoin_eq_span, hadj]
    trivial
  induction hp using Submodule.span_induction with
  | mem p hp =>
    have hw : ∃ w : List Eℂ, (w.map symbol).prod = p := by
      induction hp using Submonoid.closure_induction with
      | mem p hp =>
        obtain ⟨v, rfl⟩ := hp
        exact ⟨[v], by simp⟩
      | one => exact ⟨[], rfl⟩
      | mul p q _ _ hp hq =>
        obtain ⟨v, rfl⟩ := hp
        obtain ⟨w, rfl⟩ := hq
        exact ⟨v ++ w, by rw [List.map_append, List.prod_append]⟩
    obtain ⟨w, rfl⟩ := hw
    exact exists_symmetricDifferential_word_eval_mul x w r
  | zero => exact ⟨0, by simp⟩
  | add p p' _ _ hp hp' =>
    obtain ⟨q, hq⟩ := hp
    obtain ⟨q', hq'⟩ := hp'
    exact ⟨q + q', fun g => by simp only [map_add, LinearMap.add_apply, hq, hq']⟩
  | smul a p _ hp =>
    obtain ⟨q, hq⟩ := hp
    exact ⟨a • q, fun g => by simp only [map_smul, LinearMap.smul_apply, hq]⟩

variable [FiniteDimensional ℝ E]

/-- The exponential germ associated to a complexified linear form. -/
def exponentialGerm (x : E) (ν : Eℂ →ₗ[ℂ] ℂ) : SmoothCartesianGerm x :=
  let L : E →L[ℝ] ℂ :=
    ((ν.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ E 1)).toContinuousLinearMap
  ofFunction (fun y => Complex.exp (L y)) L.contDiff.contDiffAt.cexp

@[simp]
theorem eval_exponentialGerm (x : E) (ν : Eℂ →ₗ[ℂ] ℂ) :
    eval x (exponentialGerm x ν) = Complex.exp (ν (1 ⊗ₜ[ℝ] x)) := rfl

private theorem complexDirectional_exponentialGerm (x : E) (ν : Eℂ →ₗ[ℂ] ℂ) (v : Eℂ) :
    complexDirectional x v (exponentialGerm x ν) = ν v • exponentialGerm x ν := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add, Derivation.add_apply, hv, hw, add_smul]
  | tmul c v =>
    rw [complexDirectional_tmul, Derivation.smul_apply,
      ← show c • ((1 : ℂ) ⊗ₜ[ℝ] v) = c ⊗ₜ[ℝ] v by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
    change c • _ = (c * ν (1 ⊗ₜ[ℝ] v)) • _
    rw [← smul_smul]
    congr 1
    let L : E →L[ℝ] ℂ :=
      ((ν.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ E 1)).toContinuousLinearMap
    have hL : ContDiffAt ℝ ∞ (fun y => Complex.exp (L y)) x := L.contDiff.contDiffAt.cexp
    change directional x v (ofFunction (fun y => Complex.exp (L y)) hL) =
      L v • ofFunction (fun y => Complex.exp (L y)) hL
    rw [directional_ofFunction]
    apply (ofFunction_eq_iff (hg := hL.const_smul (L v))).mpr
    refine Filter.Eventually.of_forall fun y => ?_
    change fderiv ℝ (fun z => Complex.exp (L z)) y v = L v * Complex.exp (L y)
    rw [(L.hasFDerivAt (x := y)).cexp.fderiv, smul_apply, smul_eq_mul, mul_comm]

/-- The exponential germs are joint eigenvectors of the constant-coefficient
operators, with eigenvalues given by evaluation of the polynomial symbols. -/
theorem symmetricDifferential_exponentialGerm (x : E) (ν : Eℂ →ₗ[ℂ] ℂ) (p : S) :
    symmetricDifferential x p (exponentialGerm x ν) =
      (SymmetricAlgebra.lift ν p) • exponentialGerm x ν := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
  | ι v =>
    rw [symmetricDifferential_ι, SymmetricAlgebra.lift_ι_apply]
    exact complexDirectional_exponentialGerm x ν v
  | mul p q hp hq =>
    rw [map_mul (symmetricDifferential x), Module.End.mul_apply, hq, map_smul, hp,
      map_mul (SymmetricAlgebra.lift ν), smul_smul, mul_comm]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_smul]

end Langlands.Analysis.SmoothCartesianGerm
