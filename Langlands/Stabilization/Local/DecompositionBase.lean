import Langlands.ClassFieldTheory.Global.DecompositionField
import Langlands.Global.Adelic
import Langlands.Global.AdelicFunctoriality.Norm
import Mathlib.NumberTheory.NumberField.Completion.Ramification

/-! # Passing to the decomposition field at the distinguished place -/

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.ClassFieldTheory.Global
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local.DecompositionBase

universe u

/-- At the restriction of a chosen place to its decomposition field,
the base completion is unchanged and the place has a unique prolongation. -/
def Statement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E],
    (∀ (v : FinitePlace F) (w : FinitePlacesAbove E v),
      let K := decompositionField v w.val
      ∃ t : FinitePlacesAbove K v,
        w.val.asIdeal.LiesOver t.val.asIdeal ∧
        Nonempty (FiniteCompletion K t.val ≃ₐ[FiniteCompletion F v] FiniteCompletion F v) ∧
        Subsingleton (FinitePlacesAbove E t.val)) ∧
    (∀ (v : InfinitePlace F) (w : InfinitePlacesAbove E v),
      let K := IntermediateField.fixedField (MulAction.stabilizer (E ≃ₐ[F] E) w.val)
      ∃ t : InfinitePlacesAbove K v,
        w.val.LiesOver t.val ∧
        Nonempty (InfiniteCompletion K t.val ≃ₐ[InfiniteCompletion F v] InfiniteCompletion F v) ∧
        Subsingleton (InfinitePlacesAbove E t.val))

end Langlands.Stabilization.Local.DecompositionBase
