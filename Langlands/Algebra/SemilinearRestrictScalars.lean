import Mathlib.Algebra.Algebra.Tower

/-! # Restricting scalars for a semilinear map -/

namespace Langlands.Algebra

/-- A map semilinear along an `R`-algebra homomorphism is `R`-linear when the
module actions are compatible with the algebra maps. -/
def restrictScalarsAlongAlgHom {R A B M N : Type*}
    [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    [AddCommMonoid M] [AddCommMonoid N] [Module A M] [Module B N]
    [Module R M] [Module R N] [IsScalarTower R A M] [IsScalarTower R B N]
    (g : A →ₐ[R] B) (t : M →ₛₗ[g.toRingHom] N) : M →ₗ[R] N := by
  letI : Module A N := Module.compHom N g.toRingHom
  letI : IsScalarTower R A N := IsScalarTower.of_algebraMap_smul fun r n => by
    change g (algebraMap R A r) • n = r • n
    rw [g.commutes, IsScalarTower.algebraMap_smul B]
  let tA : M →ₗ[A] N :=
    { toFun := t
      map_add' := t.map_add
      map_smul' := t.map_smulₛₗ }
  exact tA.restrictScalars R

end Langlands.Algebra
