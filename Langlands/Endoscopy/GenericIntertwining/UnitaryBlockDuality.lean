import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs
import Langlands.Endoscopy.Parameter.ConjugateTensorOrder

/-! # Duality of opposite unitary Artin blocks -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Parameter ClassicalReflection
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open scoped Classical

universe u v

/-- Opposite signed Asai or induced mixed pairs are dual as genuine
Weil–Deligne representations, including the monodromy operator. -/
def UnitaryBlockDualityStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (D : Extension F)
    (hd : Module.finrank F.Carrier D.field = 2) (s : Tower.base F) (hs : s ∉ Tower.sub F D),
    let S : QuadraticWeilLift F D := ⟨hd,s.val,hs⟩
    (∀ (r : ℕ) {m : ℕ} (X Z : LRep .nonarchimedean (weilSubgroup F D) m),
      lClassOf Z = lClassOf (dualL (S.conjugateL X)) →
      Nonempty (WeilDeligneRepresentation.Equiv
        (artinFactorPair.{u,v} F (baseExtension F) (Tower.asaiL r hd s hs X)).dual
        (artinFactorPair.{u,v} F (baseExtension F) (Tower.asaiL r hd s hs Z)))) ∧
    ∀ (r : ℕ) {n : ℕ} (L : Levi .linear n)
      (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F D) d)
      (pair : Weight n → Pair.{u,v} F (baseExtension F)), UnitaryBlockPairs hd s hs r L X pair →
    ∀ χ ∈ standardWeights L, ∀ χ' ∈ standardWeights L,
      χ - χ' ≠ 0 → χ - χ' ∈ restrictedCoroots L →
      (χ' = -χ → ∃ Z : LRep .nonarchimedean (weilSubgroup F D) (X χ).1,
        X χ' = ⟨_, Z⟩ ∧ lClassOf Z = lClassOf (dualL (S.conjugateL (X χ).2))) →
      Nonempty (WeilDeligneRepresentation.Equiv (pair (χ - χ')).dual (pair (-(χ - χ'))))

end Langlands.Endoscopy.GenericIntertwining
