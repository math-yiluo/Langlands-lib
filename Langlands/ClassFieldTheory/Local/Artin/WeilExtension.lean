import Langlands.ClassFieldTheory.Local.Artin.ArtinLift
import Langlands.ClassFieldTheory.Local.LocalFieldIntegerExtension
import Langlands.Weil.Local.Assembly
import Mathlib.FieldTheory.SeparableClosure

/-! # Weil groups and Artin lifts in finite separable extensions -/

universe v

namespace Langlands.ClassFieldTheory.Local.Artin

open LocalClassField Weil.Local.SepClosed

/-- The actual Weil subgroup of a finite separable extension in a common separable
closure, with its geometric reciprocity norm compatibility. -/
def WeilExtensionNormStatement : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [ValuativeRel K] [ValuativeRel E]
    [TopologicalSpace K] [TopologicalSpace E] [IsNonarchimedeanLocalField K]
    [IsNonarchimedeanLocalField E] [Algebra K E] [FiniteDimensional K E]
    [Algebra.IsSeparable K E] [ValuativeExtension K E]
    (Ω : Type v) [Field Ω] [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω]
    [IsSepClosure K Ω] [IsSepClosure E Ω] [IsSepClosed Ω],
    Continuous (algebraMap K E) →
    (∀ (x : Eˣ) (σ : Gal(Ω/E)), IsArithmeticArtinLift E Ω x σ →
      IsArithmeticArtinLift K Ω (normUnits K E x) (σ.restrictScalars K)) ∧
    ∃ i : localWeilGroup E Ω →ₜ* localWeilGroup K Ω,
      Topology.IsEmbedding i ∧
      (∀ w, localProjection K Ω (i w) = (localProjection E Ω w).restrictScalars K) ∧
      (∀ w, localDegreeInt K Ω (i w) = (localResidueDegree K E : ℤ) * localDegreeInt E Ω w) ∧
      (∀ w, w ∈ Set.range i ↔ ∀ x : E, localProjection K Ω w (algebraMap E Ω x) =
        algebraMap E Ω x) ∧
      ∀ (r : localWeilGroup K Ω → Kˣ) (s : localWeilGroup E Ω → Eˣ),
        (∀ w, IsArithmeticArtinLift K Ω (r w)⁻¹ (localProjection K Ω w)) →
        (∀ w, IsArithmeticArtinLift E Ω (s w)⁻¹ (localProjection E Ω w)) →
        ∀ w, r (i w) = normUnits K E (s w)

end Langlands.ClassFieldTheory.Local.Artin
