import Langlands.ClassFieldTheory.Local.Artin.ArtinLift
import Mathlib.FieldTheory.SeparableClosure

/-! # Separation by finite Artin symbols over nonarchimedean local fields -/

universe v

namespace Langlands.ClassFieldTheory.Local.Artin

/-- Finite abelian norm groups separate points. Consequently the geometric symbols in
any separably closed overfield determine their argument, as does an arithmetic Artin lift. -/
def FiniteSymbolSeparationStatement : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K],
    (∀ x : Kˣ, x ≠ 1 → ∃ D : IntermediateField K (SeparableClosure K),
      ∃ _ : FiniteDimensional K D, IsAbelianGalois K D ∧ x ∉ LocalClassField.normSubgroup K D) ∧
    ∀ (Ω : Type v) [Field Ω] [Algebra K Ω] [IsSepClosed Ω],
      (∀ a b : Kˣ, (∀ (L : IntermediateField K Ω) [FiniteDimensional K L]
        [IsAbelianGalois K L], geometricFiniteArtin K L a = geometricFiniteArtin K L b) →
        a = b) ∧
      ∀ (a b : Kˣ) (σ : Gal(Ω/K)), IsArithmeticArtinLift K Ω a σ →
        IsArithmeticArtinLift K Ω b σ → a = b

end Langlands.ClassFieldTheory.Local.Artin
