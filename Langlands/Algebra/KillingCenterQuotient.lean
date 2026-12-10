import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Quotient

/-!
# The Killing form on the quotient by the center

An adjoint endomorphism factors through the quotient by the center.
In finite dimension, cyclicity of trace identifies the quotient Killing
form with the original form. Over a field of characteristic zero, the
quotient Killing form is nondegenerate when the solvable radical is the center.
-/

noncomputable section

open Function LieAlgebra Module

namespace Langlands.Algebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

local notation "Z" => LieAlgebra.center K L
local notation "S" => L ⧸ Z

/-- The quotient by the center, as a Lie homomorphism. -/
def centerQuotientLieHom : L →ₗ⁅K⁆ S where
  toLinearMap := (Z).toSubmodule.mkQ
  map_lie' := rfl

theorem centerQuotientLieHom_surjective :
    Surjective (centerQuotientLieHom (K := K) (L := L)) :=
  (Z).toSubmodule.mkQ_surjective

theorem centerQuotientLieHom_eq_zero_iff (x : L) :
    centerQuotientLieHom (K := K) x = 0 ↔ x ∈ Z :=
  Submodule.Quotient.mk_eq_zero (Z).toSubmodule

/-- The adjoint endomorphism of `x`, with its input taken modulo the center. -/
def adjointOnCenterQuotient (x : L) : S →ₗ[K] L :=
  (Z).toSubmodule.liftQ (LieAlgebra.ad K L x) fun _ hz => hz x

local notation "π" => centerQuotientLieHom (K := K) (L := L)

@[simp]
theorem adjointOnCenterQuotient_apply_mk (x y : L) :
    adjointOnCenterQuotient (K := K) x (π y) = ⁅x, y⁆ := rfl

theorem centerQuotientLieHom_comp_adjointOnCenterQuotient (x : L) :
    (π).toLinearMap.comp (adjointOnCenterQuotient x) = LieAlgebra.ad K S (π x) := by
  apply LinearMap.ext
  intro y
  obtain ⟨y, rfl⟩ := centerQuotientLieHom_surjective y
  change π (adjointOnCenterQuotient x (π y)) = ⁅π x, π y⁆
  rw [adjointOnCenterQuotient_apply_mk, (π).map_lie]

variable [FiniteDimensional K L]

/-- Taking the quotient by the center preserves the Killing pairing. -/
theorem killingForm_centerQuotient (x y : L) :
    killingForm K S (π x) (π y) = killingForm K L x y := by
  let a := adjointOnCenterQuotient (K := K) x
  let b := adjointOnCenterQuotient (K := K) y
  rw [killingForm_apply_apply, killingForm_apply_apply,
    ← centerQuotientLieHom_comp_adjointOnCenterQuotient x,
    ← centerQuotientLieHom_comp_adjointOnCenterQuotient y]
  change LinearMap.trace K S (((π).toLinearMap.comp a).comp ((π).toLinearMap.comp b)) =
    LinearMap.trace K L ((LieAlgebra.ad K L x).comp (LieAlgebra.ad K L y))
  rw [LinearMap.comp_assoc]
  have h := (LinearMap.trace_comp_comm' (π).toLinearMap (a.comp ((π).toLinearMap.comp b))).symm
  exact h

variable [CharZero K]

/-- A Lie algebra with central solvable radical has a quotient by its
center with nondegenerate Killing form. -/
theorem isKilling_centerQuotient
    (h : LieAlgebra.radical K L = Z) : LieAlgebra.IsKilling K S := by
  constructor
  apply le_antisymm _ bot_le
  intro u hu
  obtain ⟨x, rfl⟩ := centerQuotientLieHom_surjective u
  have hx : x ∈ LieIdeal.killingCompl K L ⊤ := by
    apply (LieIdeal.mem_killingCompl K L ⊤).mpr
    intro y _
    rw [← killingForm_centerQuotient y x]
    exact (LieIdeal.mem_killingCompl K S ⊤).mp hu (π y) (LieSubmodule.mem_top _)
  have hz : x ∈ Z := h ▸ (LieAlgebra.killingCompl_top_le_radical K L hx)
  rw [LieSubmodule.mem_bot]
  exact (centerQuotientLieHom_eq_zero_iff x).mpr hz

end Langlands.Algebra
