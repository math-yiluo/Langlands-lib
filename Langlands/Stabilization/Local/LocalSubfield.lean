import Langlands.Global.Adelic
import Langlands.Global.AdelicFunctoriality.Norm
import Mathlib.FieldTheory.Galois.Basic

/-! # Descending a prescribed local Galois subfield in a splitting extension -/

open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local.LocalSubfield

universe u

/-- A local subextension of a Galois splitting extension at a place of
full local degree descends with the given embedding and the same degree. -/
def Statement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E],
    (∀ (v : FinitePlace F) (w : FinitePlacesAbove E v),
      Subsingleton (FinitePlacesAbove E v) →
      ∀ (S : IntermediateField (FiniteCompletion F v) (FiniteCompletion E w.val))
        [IsGalois (FiniteCompletion F v) S],
      ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (_ : Algebra K E)
        (_ : IsScalarTower F K E) (_ : IsGalois F K) (t : FinitePlacesAbove K v),
        w.val.asIdeal.LiesOver t.val.asIdeal ∧ Subsingleton (FinitePlacesAbove K v) ∧
        Module.finrank F K = Module.finrank (FiniteCompletion F v) S ∧
        (∀ x : E, x ∈ Set.range (algebraMap K E) ↔
          algebraMap E (FiniteCompletion E w.val) x ∈ S) ∧
        ∃ e : FiniteCompletion K t.val ≃ₐ[FiniteCompletion F v] S,
          ∀ x : K, (e (algebraMap K (FiniteCompletion K t.val) x) : FiniteCompletion E w.val) =
            algebraMap E (FiniteCompletion E w.val) (algebraMap K E x)) ∧
    (∀ (v : InfinitePlace F) (w : InfinitePlacesAbove E v),
      Subsingleton (InfinitePlacesAbove E v) →
      ∀ (S : IntermediateField (InfiniteCompletion F v) (InfiniteCompletion E w.val))
        [IsGalois (InfiniteCompletion F v) S],
      ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (_ : Algebra K E)
        (_ : IsScalarTower F K E) (_ : IsGalois F K) (t : InfinitePlacesAbove K v),
        w.val.LiesOver t.val ∧ Subsingleton (InfinitePlacesAbove K v) ∧
        Module.finrank F K = Module.finrank (InfiniteCompletion F v) S ∧
        (∀ x : E, x ∈ Set.range (algebraMap K E) ↔
          algebraMap E (InfiniteCompletion E w.val) x ∈ S) ∧
        ∃ e : InfiniteCompletion K t.val ≃ₐ[InfiniteCompletion F v] S,
          ∀ x : K, (e (algebraMap K (InfiniteCompletion K t.val) x) : InfiniteCompletion E w.val) =
            algebraMap E (InfiniteCompletion E w.val) (algebraMap K E x))

end Langlands.Stabilization.Local.LocalSubfield
