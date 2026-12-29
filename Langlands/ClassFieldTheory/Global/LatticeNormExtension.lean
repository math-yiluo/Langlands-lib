import Langlands.ClassFieldTheory.Global.Cohomology

/-! # Extension of idèle-class maps modulo norms -/

noncomputable section

namespace Langlands.ClassFieldTheory.Global

open NumberField Langlands.Global.AdelicFunctoriality
open scoped NumberField

universe u

/-- The norm on maps from a lattice with Galois action to the idèle classes. -/
def latticeClassNorm (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] {X : Type u} [AddCommGroup X]
    (A : Gal(E/F) →* Module.End ℤ X) (v : Multiplicative X →* IdeleClassGroup (𝓞 E) E)
    (x : X) : IdeleClassGroup (𝓞 E) E :=
  ∏ g : Gal(E/F), relativeIdeleClassAut F E g (v (.ofAdd (A g⁻¹ x)))

/-- If the map on relations annihilates the connecting classes in degree two,
it extends equivariantly up to the norm of an arbitrary map on the relations. -/
def LatticeNormExtensionStatement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E]
    (X Y : Type u) [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (A : Gal(E/F) →* Module.End ℤ X) (B : Gal(E/F) →* Module.End ℤ Y)
    (i : X →ₗ[ℤ] Y), Function.Injective i → (∀ g x, i (A g x) = B g (i x)) →
    ∀ (p : Multiplicative X →* IdeleClassGroup (𝓞 E) E),
      (∀ g x, p (.ofAdd (A g x)) = relativeIdeleClassAut F E g (p (.ofAdd x))) →
      (∀ (b : Gal(E/F) → Y) (d : Gal(E/F) → Gal(E/F) → X), b 1 = 0 →
        (∀ g h, i (d g h) = b g + B g (b h) - b (g * h)) →
        ∃ a : Gal(E/F) → IdeleClassGroup (𝓞 E) E,
          ∀ g h, p (.ofAdd (d g h)) = a g * relativeIdeleClassAut F E g (a h) / a (g * h)) →
      ∃ (f : Multiplicative Y →* IdeleClassGroup (𝓞 E) E)
        (v : Multiplicative X →* IdeleClassGroup (𝓞 E) E),
        (∀ g y, f (.ofAdd (B g y)) = relativeIdeleClassAut F E g (f (.ofAdd y))) ∧
        ∀ x, p (.ofAdd x) = f (.ofAdd (i x)) * latticeClassNorm F E A v x

end Langlands.ClassFieldTheory.Global
