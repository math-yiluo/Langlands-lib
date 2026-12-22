import Langlands.Stabilization.Local.UniformExtension
import Langlands.Global.AdelicFunctoriality.Norm

/-! # Totally split auxiliary extensions for globalization -/

open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local.SplitAuxiliary

universe u

/-- A finite Galois extension of arbitrarily large degree splitting every
archimedean place and the specified finite places completely. -/
def Statement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (S : Finset (FinitePlace F)) (n : ℕ),
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (_ : IsGalois F K),
      n ≤ Module.finrank F K ∧
      (∀ v ∈ S, Fintype.card (FinitePlacesAbove K v) = Module.finrank F K ∧
        ∀ w : FinitePlacesAbove K v,
          Nonempty (FiniteCompletion K w.val ≃ₐ[FiniteCompletion F v] FiniteCompletion F v)) ∧
      ∀ v : InfinitePlace F, Fintype.card (InfinitePlacesAbove K v) = Module.finrank F K ∧
        ∀ w : InfinitePlacesAbove K v,
          Nonempty (InfiniteCompletion K w.val ≃ₐ[InfiniteCompletion F v] InfiniteCompletion F v)

end Langlands.Stabilization.Local.SplitAuxiliary
