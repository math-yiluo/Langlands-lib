import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs

/-! # Duality of the classical Artin blocks -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Parameter ClassicalReflection
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart

universe u v

/-- Opposite blocks are dual, including the monodromy operators. The
signed square needs the contragredient parameter on the opposite block. -/
def PadicBlockDualityStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    (∀ (E : Extension F) {m n : ℕ}
      (X : LRep .nonarchimedean (weilSubgroup F E) m)
      (Y : LRep .nonarchimedean (weilSubgroup F E) n),
      Nonempty (WeilDeligneRepresentation.Equiv (artinFactorPair.{u,v} F E (mixedL X Y)).dual
        (artinFactorPair.{u,v} F E (mixedL Y X)))) ∧
    (∀ (E : Extension F) {m : ℕ} (δ : ℂ), δ * δ = 1 →
      ∀ X Z : LRep .nonarchimedean (weilSubgroup F E) m, lClassOf Z = lClassOf (dualL X) →
      Nonempty (WeilDeligneRepresentation.Equiv (artinFactorPair.{u,v} F E (squareL δ X)).dual
        (artinFactorPair.{u,v} F E (squareL δ Z)))) ∧
    ∀ {k : Kind} {n : ℕ} (L : Levi k n)
      (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (Tower.base F) d)
      (pair : Weight n → Pair.{u,v} F (baseExtension F)), BlockPairs L X pair →
    ∀ χ ∈ standardWeights L, ∀ χ' ∈ standardWeights L,
      χ - χ' ≠ 0 → χ - χ' ∈ restrictedCoroots L →
      (χ' = -χ → ∃ Z : LRep .nonarchimedean (Tower.base F) (X χ).1,
        X χ' = ⟨_, Z⟩ ∧ lClassOf Z = lClassOf (dualL (X χ).2)) →
      Nonempty (WeilDeligneRepresentation.Equiv (pair (χ - χ')).dual (pair (-(χ - χ'))))

end Langlands.Endoscopy.GenericIntertwining
