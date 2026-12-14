import Langlands.AbelianScheme.PDivisibleGroupFunctor
import Langlands.Geometry.FormalGroup.DieudonneRationalRealization

/-! # Faithfulness on the rational Dieudonné module -/

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands Langlands.AbelianScheme
open scoped TensorProduct Padic

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- An additive comparison with the indicated values on scaled integral
morphisms is faithful on the full p-adic scalar extension. -/
def VirtualCrystalInjectionStatement (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [CharP k p] [PerfectRing k p] (D : DieudonneRealization p k)
    (A B : AbelianScheme (Spec (CommRingCat.of k))) : Prop :=
  let F := pDivisibleGroupFunctor (CommRingCat.of k) p
  let K := FractionRing (WittVector p k)
  ∀ L : ℚ_[p] ⊗[ℚ] Hom0 A B →+ ((D.obj (F.obj B)).RationalSpace →ₗ[K]
        (D.obj (F.obj A)).RationalSpace),
    (∀ (a : ℚ_[p]) (f : A ⟶ B), L (a ⊗ₜ[ℚ] homToHom0 f) =
      DieudonneModule.padicToWittFraction p k a •
        (D.mapHom _ _ (F.map f)).val.baseChange K) → Function.Injective L

end Langlands.Shimura.PEL.KottwitzPointCount
