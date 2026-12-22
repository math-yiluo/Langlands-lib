import Langlands.Global.Adelic
import Langlands.Global.AdelicFunctoriality.Norm
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! # Repetition of a place of full local degree after split base change -/

open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local.GoodExtension

universe u

/-- Number-field construction for the good extensions of X.7.6. At any
prescribed places with a single prolongation in the original splitting
field there are at least `n` copies with the same property in the compositum. -/
def Statement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] (S : Finset (FinitePlace F)) (T : Finset (InfinitePlace F)) (n : ℕ),
    (S.Nonempty ∨ T.Nonempty) →
    (∀ v ∈ S, Subsingleton (FinitePlacesAbove E v)) →
    (∀ v ∈ T, Subsingleton (InfinitePlacesAbove E v)) →
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (_ : IsGalois F K)
      (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra K L)
      (_ : Algebra E L) (_ : IsScalarTower F K L) (_ : IsScalarTower F E L) (_ : IsGalois K L),
      IntermediateField.adjoin K (Set.range (algebraMap E L)) = ⊤ ∧
      Module.finrank K L = Module.finrank F E ∧
      (∀ v ∈ S, Nonempty (Fin n ↪ FinitePlacesAbove K v) ∧
        ∀ w : FinitePlacesAbove K v,
          Nonempty (FiniteCompletion K w.val ≃ₐ[FiniteCompletion F v] FiniteCompletion F v) ∧
          Subsingleton (FinitePlacesAbove L w.val)) ∧
      ∀ v ∈ T, Nonempty (Fin n ↪ InfinitePlacesAbove K v) ∧
        ∀ w : InfinitePlacesAbove K v,
          Nonempty (InfiniteCompletion K w.val ≃ₐ[InfiniteCompletion F v] InfiniteCompletion F v) ∧
          Subsingleton (InfinitePlacesAbove L w.val)

end Langlands.Stabilization.Local.GoodExtension
