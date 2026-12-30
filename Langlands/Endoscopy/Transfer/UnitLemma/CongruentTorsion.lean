import Langlands.AlgebraicGeometry.HenselianFiniteFixedPointLifting
import Langlands.GroupScheme.SymmetricTranslation

/-! # Congruent torsion elements and the first congruence subgroup -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.UnitLemma
universe u v

/-- The two elements can lie in a larger group, as for a central translate or
an automorphism component. Only the second conjugation has to act on the model. -/
def CongruentTorsionStatement : Prop :=
  ∀ {R k : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
    [Field k] [Algebra R k], Function.Surjective (algebraMap R k) →
    ∀ (G : GroupScheme (Spec (CommRingCat.of R))) [Smooth G.X.hom],
    let S := Over.mk (𝟙 (Spec (CommRingCat.of R)))
    let ρ : Over.mk (Spec.algebraMap R k) ⟶ S := Over.homMk (Spec.algebraMap R k) (by simp [S])
    ∀ {H : Type v} [Group H] (j : (S ⟶ G.X) →* H), Function.Injective j →
    ∀ (x y : H) (α : Aut G) (m : ℕ), 0 < m → IsUnit (m : R) →
      x ^ m = 1 → y ^ m = 1 → α ^ m = 1 →
      (∀ s, j (s ≫ α.asIso.hom.hom.hom) = y * j s * y⁻¹) →
      (∃ d, ρ ≫ d = 1 ∧ j d = y * x⁻¹) →
      ∃ a, ρ ≫ a = 1 ∧ j a * x * (j a)⁻¹ = y

end Langlands.Endoscopy.Transfer.UnitLemma
