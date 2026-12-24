import Langlands.Stabilization.Ordinary.Local.FullPlaceVanishing

/-! # Approximating norms at a single full decomposition place -/

open CategoryTheory Langlands.Tate Langlands.ClassFieldTheory.Local
open scoped MonoidalCategory

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u v

/-- Global tensor norms projected to the given completion approximate every
local tensor norm. Only continuity on the individual cocharacters is required. -/
def FullPlaceApproximationStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (M D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (P : FullPlace M)
    (T : Type v) [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    (t : (M ⊗ D).ρ.invariants ≃+ T),
    (∀ d : D, Continuous (P.localNorm t d)) →
    ∀ y : (M ⊗ D).V, t (normToInvariants (M ⊗ D) y) ∈
      ((P.readAt t).comp ((principal D).comp
        (normToInvariants (unitsRepresentation F E ⊗ D)).toAddMonoidHom)).range.topologicalClosure

end Langlands.Stabilization.Ordinary.Local
