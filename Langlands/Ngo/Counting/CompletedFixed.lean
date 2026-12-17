import Langlands.Galois.Local.SeparableUnramifiedNormedCompletion
import Langlands.Ngo.Counting.CyclicCocycle

/-! # Fixed scalars in the completed maximal unramified extension -/

namespace Langlands.Ngo.Counting

open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion

universe u

/-- The canonical coefficient embedding intertwines Frobenius and its extension
by continuity. The fixed field in the completion is the base local field. -/
def CompletedFixedStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    let U := inertiaFixedField F
    let L := CompletedField F
    ∃! j : U →ₐ[F] L, (∀ a, j a = ((fixedFieldEquiv F).symm a : CompletedField F)) ∧
      ∀ Fr : Gal(SeparableClosure F/F), IsFrobeniusLift (separableInertia F) Fr →
        let σ := completedFieldAut F (Fr.restrictNormal U)
        (∀ a, j (Fr.restrictNormal U a) = σ (j a)) ∧
        ∀ x, σ x = x ↔ ∃ c : F, algebraMap F L c = x

end Langlands.Ngo.Counting
