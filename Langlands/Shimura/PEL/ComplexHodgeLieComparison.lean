import Langlands.AbelianScheme.ComplexRegularModule
import Langlands.Shimura.PEL.RegularHodgeReal
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # The determinant on the regular Hodge summand and the actual complex Lie space -/

noncomputable section

open CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.ComplexExponentialSystem

open Langlands.Shimura.RegularHodge

variable (u : ComplexExponentialSystem) {X : AbelianScheme ComplexBase}
  {D : Type} [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
  (i : D →ₐ[ℚ] Rationalization.End X)
  (f : u.RegularPeriodFrame i)

set_option quotPrecheck false in
local notation "V" => (Fin (u.obj X).dimension → ℂ)
local notation "h" => u.realRegularPeriodHom i f
local notation "e" => u.realRegularPeriodEquiv i f

/-- The actual Hodge summand of the transported real period complex
structure is the normalized complex Lie space. -/
def regularPeriodHodgeLieEquiv : submodule h ≃ₗ[ℂ] V := by
  let r := (realHodgeEquiv h).symm.trans e
  have hI (x : submodule h) : r (Complex.I • x) = Complex.I • r x := by
    have he : (realHodgeEquiv h).symm (Complex.I • x) = (realHodgeEquiv h).symm x * h Complex.I := by
      apply (realHodgeEquiv h).injective
      rw [LinearEquiv.apply_symm_apply, realHodgeEquiv_I, LinearEquiv.apply_symm_apply]
    change e ((realHodgeEquiv h).symm (Complex.I • x)) = _
    rw [he, realRegularPeriodHom_apply]
    rfl
  refine { r.toEquiv with map_add' := r.map_add, map_smul' := fun z x => ?_ }
  change r (z • x) = z • r x
  rw [← Complex.re_add_im z, add_smul, mul_smul, map_add, add_smul, mul_smul]
  change r ((algebraMap ℝ ℂ z.re) • x) +
    r ((algebraMap ℝ ℂ z.im) • (Complex.I • x)) = _
  simp only [algebraMap_smul, map_smul, hI, Complex.coe_smul]

/-- The period Hodge identification intertwines the rational left action
with the differential of the original rational endomorphism. -/
theorem regularPeriodHodgeLieEquiv_left (a : D) (x : submodule h) :
    u.regularPeriodHodgeLieEquiv i f
        (leftAction h ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] a)) x) =
      u.rationalCoordinateDifferential (i a).asHom (u.regularPeriodHodgeLieEquiv i f x) := by
  let g := realHodgeEquiv h
  have hleft : g.symm (leftAction h ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] a)) x) =
      ((1 : ℝ) ⊗ₜ[ℚ] a) * g.symm x := by
    apply g.injective
    rw [g.apply_symm_apply]
    change _ = realHodgeEquiv h (((1 : ℝ) ⊗ₜ[ℚ] a) * g.symm x)
    rw [realHodgeEquiv_left, show realHodgeEquiv h (g.symm x) = x from g.apply_symm_apply x]
  change e (g.symm (leftAction h _ x)) = u.rationalCoordinateDifferential (i a).asHom (e (g.symm x))
  rw [hleft, realRegularPeriodEquiv_left]

/-- The two actual endomorphisms have the same characteristic polynomial. -/
theorem regularPeriodHodgeLieCharpoly (a : D) :
    Langlands.Shimura.RegularHodge.charpoly h ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] a)) =
      (u.rationalCoordinateDifferential (i a).asHom).charpoly := by
  let g := u.regularPeriodHodgeLieEquiv i f
  let T := leftAction h ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] a))
  have he : g.conj T = u.rationalCoordinateDifferential (i a).asHom := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := g.surjective x
    change g (T (g.symm (g y))) = u.rationalCoordinateDifferential (i a).asHom (g y)
    rw [g.symm_apply_apply]
    exact regularPeriodHodgeLieEquiv_left u i f a y
  exact ((LinearEquiv.charpoly_conj g T).symm.trans (congrArg LinearMap.charpoly he))

end Langlands.AbelianScheme.ComplexExponentialSystem
