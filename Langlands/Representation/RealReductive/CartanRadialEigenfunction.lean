import Langlands.Representation.RealReductive.CartanInvariantEigenvectors
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Finite exponential expansion for invariant radial equations -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace Langlands.RealReductive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A solution of all first-order equations with linear weight `ω` is a constant
multiple of its exponential on an open preconnected set. -/
theorem exists_eq_const_mul_exp_of_fderiv_eq_mul
    (ω : E →L[ℝ] ℂ) (f : E → ℂ) {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected U) (hf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hode : ∀ x ∈ U, ∀ y, fderiv ℝ f x y = ω y * f x) :
    ∃ c : ℂ, Set.EqOn f (fun x => c * Complex.exp (ω x)) U := by
  let g (x : E) := Complex.exp (-(ω x)) * f x
  have hg (x : E) (hx : x ∈ U) : HasFDerivAt g (0 : E →L[ℝ] ℂ) x := by
    have hω : HasFDerivAt (fun z : E => -(ω z)) (-ω) x := ω.hasFDerivAt.neg
    have hprod := hω.cexp.mul (hf x hx).hasFDerivAt
    convert hprod using 1
    ext y
    simp only [zero_apply, add_apply, smul_apply, neg_apply, smul_eq_mul, hode x hx]
    ring
  obtain ⟨c, hc⟩ := hU.exists_is_const_of_fderiv_eq_zero hconn
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hg x hx).fderiv)
  refine ⟨c, fun x hx => ?_⟩
  calc
    f x = Complex.exp (ω x) * g x := by
      change f x = Complex.exp (ω x) * (Complex.exp (-(ω x)) * f x)
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (ω x) * c := by rw [hc x hx]
    _ = c * Complex.exp (ω x) := mul_comm _ _

variable {W : Type*} [Fintype W]

private theorem exists_separating_cartan_direction (ω : W → E →L[ℝ] ℂ)
    (hω : Function.Injective ω) : ∃ y : E, Function.Injective (fun j => ω j y) := by
  classical
  let D := {p : W × W // p.1 ≠ p.2}
  let K (p : D) : Submodule ℝ E := (ω p.val.1 - ω p.val.2).toLinearMap.ker
  have hK (p : D) : K p ≠ ⊤ := by
    intro hp
    have heq : ω p.val.1 = ω p.val.2 := by
      ext y
      exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.ker_eq_top.mp hp) y)
    exact p.property (hω heq)
  obtain ⟨y, hy⟩ := Submodule.exists_forall_notMem_of_forall_ne_top K hK
  refine ⟨y, fun {j k} h => ?_⟩
  by_contra hne
  exact hy ⟨(j, k), hne⟩ (LinearMap.mem_ker.mpr (sub_eq_zero.mpr h))

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module ℂ M] [Module A M]

/-- The operator `symbol y` differentiates evaluated vectors in direction `y`
at the points of `U`. -/
def IsCartanDirectionalAction (U : Set E) (eval : M →ₗ[ℂ] (E → ℂ)) (symbol : E → A) : Prop :=
  ∀ v x, x ∈ U →
    DifferentiableAt ℝ (eval v) x ∧ ∀ y, fderiv ℝ (eval v) x y = eval (symbol y • v) x

variable [Algebra ℂ A] [IsScalarTower ℂ A M]

/-- A vector satisfying the invariant radial equations at a regular orbit of
weights evaluates on a chamber to a sum of the orbit exponentials. -/
theorem exists_sum_exp_of_invariant_radial_eigen [Group W]
    (action : W →* A ≃ₐ[ℂ] A) (χ : A →ₐ[ℂ] ℂ) (ω : W → E →L[ℝ] ℂ)
    (hω : Function.Injective ω) (m : M)
    (heigen : ∀ b : A, (∀ j, action j b = b) → b • m = χ b • m)
    {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    (eval : M →ₗ[ℂ] (E → ℂ)) (symbol : E → A)
    (hdir : IsCartanDirectionalAction U eval symbol)
    (hweight : ∀ j y, χ (action j (symbol y)) = ω j y) :
    ∃ c : W → ℂ, Set.EqOn (eval m) (fun x => ∑ j, c j * Complex.exp (ω j x)) U := by
  classical
  obtain ⟨y, hy⟩ := exists_separating_cartan_direction ω hω
  have hsep : Function.Injective (fun j => χ (action j (symbol y))) := by
    simpa only [hweight] using hy
  obtain ⟨v, hsum, hv⟩ :=
    exists_sum_joint_eigenvectors_of_invariant_eigen action χ (symbol y) hsep m heigen
  have hsolution (j : W) :
      ∃ c : ℂ, Set.EqOn (eval (v j)) (fun x => c * Complex.exp (ω j x)) U := by
    apply exists_eq_const_mul_exp_of_fderiv_eq_mul (ω j) _ hU hconn
    · exact fun x hx => (hdir (v j) x hx).1
    · intro x hx z
      rw [(hdir (v j) x hx).2 z, hv j, hweight, map_smul, Pi.smul_apply, smul_eq_mul]
  choose c hc using hsolution
  refine ⟨c, fun x hx => ?_⟩
  rw [← hsum, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hc j hx

end Langlands.RealReductive
