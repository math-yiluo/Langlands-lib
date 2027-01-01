import Langlands.ClassFieldTheory.Local.Artin.ArtinLift
import Langlands.ClassFieldTheory.Local.LocalFieldOrder
import Langlands.Weil.Local.Assembly
import Mathlib.FieldTheory.SeparableClosure

/-! # Geometric reciprocity for the local Weil group of a separable closure -/

universe v

namespace Langlands.ClassFieldTheory.Local.Artin

open Weil.Local.SepClosed

/-- The geometric reciprocity map on the actual Weil group, characterized by
all finite abelian restrictions of its projection. -/
def GeometricWeilReciprocityStatement : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (Ω : Type v) [Field Ω] [Algebra K Ω]
    [IsSepClosure K Ω] [IsSepClosed Ω],
    ∃ r : localWeilGroup K Ω →ₜ* Kˣ,
      (∀ w, IsArithmeticArtinLift K Ω (r w)⁻¹ (localProjection K Ω w)) ∧
      Function.Surjective r ∧ IsOpenMap r ∧
      r.toMonoidHom.ker = (commutator (localWeilGroup K Ω)).topologicalClosure ∧
      (∀ w, normalizedUnitOrder K (.ofMul (r w)) = localDegreeInt K Ω w) ∧
      ∀ (s : localWeilGroup K Ω → Kˣ),
        (∀ w, IsArithmeticArtinLift K Ω (s w)⁻¹ (localProjection K Ω w)) → s = r

end Langlands.ClassFieldTheory.Local.Artin
