import Langlands.ClassFieldTheory.Local.Artin.ArtinLift
import Langlands.ClassFieldTheory.Local.LocalFieldOrder
import Langlands.Weil.Local.Assembly
import Mathlib.FieldTheory.SeparableClosure

/-! # Residue action and Weil degree of local Artin lifts -/

universe u v

namespace Langlands.ClassFieldTheory.Local.Artin

open Weil.Local.SepClosed ValuativeRel

/-- Arithmetic lifts act by the residue cardinality power raised to the normalized
order. The geometric convention gives positive Weil degree for a uniformizer. -/
def ArtinLiftWeilDegreeStatement : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (Ω : Type v) [Field Ω] [Algebra K Ω]
    [IsSepClosure K Ω] [IsSepClosed Ω] (a : Kˣ),
    (∀ σ : Gal(Ω/K), IsArithmeticArtinLift K Ω a σ →
      LocalGalois.SepClosed.absoluteResidueHom K Ω σ =
        Galois.FiniteField.arithmeticFrobenius 𝓀[K] ^ normalizedUnitOrder K (.ofMul a) ∧
      ∃! w : localWeilGroup K Ω, localProjection K Ω w = σ ∧
        localDegreeInt K Ω w = -normalizedUnitOrder K (.ofMul a)) ∧
    ∃ w : localWeilGroup K Ω, IsArithmeticArtinLift K Ω a⁻¹ (localProjection K Ω w) ∧
      localDegreeInt K Ω w = normalizedUnitOrder K (.ofMul a)

end Langlands.ClassFieldTheory.Local.Artin
