import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs

/-! # Existence of the base-field Weil–Deligne pairs for classical blocks -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Parameter
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart

universe u v

/-- Opposite standard weights carrying contragredient parameters determine a
continuous family of pairs in the sense of `BlockPairs`. The condition at
weight zero is ordinary self-duality of the residual parameter. -/
def ClassicalBlockPairsExistStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {k : Kind} {n : ℕ} (L : Levi k n)
    (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d),
    (∀ χ ∈ standardWeights L,
      ∃ Z : LRep .nonarchimedean (ClassicalReflection.Tower.base F) (X χ).1,
        X (-χ) = ⟨_, Z⟩ ∧ lClassOf Z = lClassOf (dualL (X χ).2)) →
    ∃ pair : Weight n → Pair.{u,v} F (baseExtension F),
      (∀ β, (pair β).toFiniteRepresentation.IsContinuous) ∧ BlockPairs L X pair

end Langlands.Endoscopy.GenericIntertwining
