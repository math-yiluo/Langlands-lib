import Langlands.Endoscopy.Nonstandard.AnnihilatorIndex
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # The fixed-to-coinvariant map of a complex torus -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard

/-- The natural homomorphism from the kernel to the cokernel. -/
def kernelToCokernel {A : Type*} [CommGroup A] (f : A →* A) :
    f.ker →* (A ⧸ f.range) :=
  (QuotientGroup.mk' f.range).comp f.ker.subtype

namespace TorusIndex
variable {X : Type*} [AddCommGroup X] (d : Module.End ℤ X)

/-- The map of complex tori dual to the endomorphism of the character lattice. -/
def pull : TorusPoints X →* TorusPoints X where
  toFun χ := χ.comp d.toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The endomorphism on the image lattice, identified with the quotient
of the original lattice by the kernel. -/
def moving : Module.End ℤ (LinearMap.range d) :=
  d.restrict (fun x _ => LinearMap.mem_range_self d x)

end TorusIndex

open TorusIndex

/-- The kernel size as a determinant, including the finite-order case
`d = 1 - θ` of the central quotient. -/
def TorusIndexStatement : Prop :=
  ∀ (X : Type*) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X],
    (∀ θ : X ≃ₗ[ℤ] X, IsOfFinOrder θ →
      Function.Injective (moving (LinearMap.id - θ.toLinearMap))) ∧
    ∀ d : Module.End ℤ X, Function.Injective (moving d) →
      Function.Surjective (kernelToCokernel (pull d)) ∧
      Finite (kernelToCokernel (pull d)).ker ∧
      Nonempty ((kernelToCokernel (pull d)).ker ≃*
        TorusPoints (LinearMap.range d ⧸ LinearMap.range (moving d))) ∧
      (Nat.card (kernelToCokernel (pull d)).ker : ℝ) =
        |LinearMap.det ((moving d).baseChange ℝ)|

end Langlands.Endoscopy.MW
