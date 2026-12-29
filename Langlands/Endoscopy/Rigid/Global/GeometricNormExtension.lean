import Langlands.ClassFieldTheory.Global.LatticeNormExtension
import Langlands.Endoscopy.Rigid.Global.GeometricClassDescent

/-! # Equivariant extension from norm approximations -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.GeometricAdeles

open NumberField Langlands.ClassFieldTheory.Global
open scoped NumberField

universe u

/-- Equivariant maps into geometric idèle classes which extend up to a lattice
norm at every splitting field extend exactly across a finite-index inclusion. -/
def GeometricNormExtensionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (X Y : Type u) [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (A : Gal(AlgebraicClosure F/F) →* Module.End ℤ X)
    (B : Gal(AlgebraicClosure F/F) →* Module.End ℤ Y)
    (i : X →ₗ[ℤ] Y), Function.Injective i → (∀ g x, i (A g x) = B g (i x)) →
    (∃ n : ℕ, 0 < n ∧ ∀ y, ∃ x, i x = n • y) →
    ∀ (E₀ : IntermediateField F (AlgebraicClosure F)) [NumberField E₀] [IsGalois F E₀],
      (∀ g ∈ E₀.fixingSubgroup, A g = 1 ∧ B g = 1) →
      ∀ (p : Multiplicative X →* ClassGroup F),
        (∀ g x, p (.ofAdd (A g x)) = actCl g (p (.ofAdd x))) →
        (∀ (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E],
          E₀ ≤ E → ∃ (A' : Gal(E/F) →* Module.End ℤ X)
            (f : Multiplicative Y →* ClassGroup F)
            (v : Multiplicative X →* IdeleClassGroup (𝓞 E) E),
            (∀ g : Gal(AlgebraicClosure F/F), A' (g.restrictNormal E) = A g) ∧
            (∀ g y, f (.ofAdd (B g y)) = actCl g (f (.ofAdd y))) ∧
            ∀ x, p (.ofAdd x) = f (.ofAdd (i x)) * upClass E (latticeClassNorm F E A' v x)) →
        ∃ f : Multiplicative Y →* ClassGroup F,
          (∀ g y, f (.ofAdd (B g y)) = actCl g (f (.ofAdd y))) ∧
          ∀ x, f (.ofAdd (i x)) = p (.ofAdd x)

end Langlands.Endoscopy.Rigid.Global.GeometricAdeles
