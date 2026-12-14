import Langlands.AbelianScheme.PDivisibleGroupFunctor

/-! # Faithfulness on the full tower of p-power torsion -/

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands Langlands.AbelianScheme
open scoped TensorProduct Padic

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- The integral comparison with morphisms of p-divisible groups is injective,
including at the residue characteristic. -/
def VirtualTowerInjectionStatement (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    (A B : AbelianScheme (Spec (CommRingCat.of k))) : Prop :=
  let F := pDivisibleGroupFunctor (CommRingCat.of k) p
  let f : (A ⟶ B) →ₗ[ℤ] (F.obj A ⟶ F.obj B) := F.mapAddHom.toIntLinearMap
  Function.Injective (f.liftBaseChange ℤ_[p])

end Langlands.Shimura.PEL.KottwitzPointCount
