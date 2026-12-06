import Langlands.Representation.Archimedean.ComplexLinkedLanglandsQuotientDuality
import Langlands.Representation.Archimedean.CentralWignerLemma

/-! # The enveloping action on the algebraic dual -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open UniversalEnvelopingAlgebra
open ComplexLinkedLanglandsQuotientDuality (tr tr_ι tr_mul bilin_envelopingAction)
open InfinitesimalCharacter (envInduction)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]

/-- The algebraic contragredient acts by negative transpose on the generators. -/
abbrev linearDualLie (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ V) :=
  contragredientLie π

@[simp] theorem linearDualLie_apply_apply (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (X : L) (f : Module.Dual ℂ V) (v : V) :
    linearDualLie π X f v = -f (π X v) := rfl

theorem lift_linearDualLie_apply (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (u : UniversalEnvelopingAlgebra ℂ L) (f : Module.Dual ℂ V) (v : V) :
    lift ℂ (linearDualLie π) u f v = f (lift ℂ π (tr u) v) :=
  bilin_envelopingAction π (linearDualLie π) (Module.Dual.eval ℂ V)
    (fun X v f => add_neg_cancel (f (π X v))) u v f

/-- The principal transpose preserves the center of the enveloping algebra. -/
theorem envelopingTranspose_mem_center {z : UniversalEnvelopingAlgebra ℂ L}
    (hz : z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) :
    tr z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) :=
  tr_mem_envelopingCenter hz

theorem lift_linearDualLie_eq_smul_one (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (u : UniversalEnvelopingAlgebra ℂ L) {c : ℂ} (h : lift ℂ π (tr u) = c • 1) :
    lift ℂ (linearDualLie π) u = c • 1 :=
  contragredient_scalar_of_tr_scalar π u c h

end Langlands.Archimedean
