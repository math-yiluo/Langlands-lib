import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs
import Langlands.Endoscopy.Parameter.ConjugateTensorOrder

/-! # Weil–Deligne pairs of conjugate-dual weight spaces -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Parameter ClassicalReflection
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart

universe u v

/-- Conjugate duality on opposite standard weights gives continuous pairs
over the base field for the mixed and signed Asai factors. -/
def UnitaryBlockPairsExistStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    (h : Module.finrank F.Carrier E.field = 2) (w : Tower.base F)
    (hw : w ∉ Tower.sub F E) (r : ℕ) {n : ℕ} (L : Levi .linear n)
    (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F E) d),
    (∀ χ ∈ standardWeights L,
      ∃ Z : LRep .nonarchimedean (weilSubgroup F E) (X χ).1,
        X (-χ) = ⟨_, Z⟩ ∧ ∀ s : QuadraticWeilLift F E,
          lClassOf Z = lClassOf (dualL (s.conjugateL (X χ).2))) →
    ∃ pair : Weight n → Pair.{u,v} F (baseExtension F),
      (∀ β, (pair β).toFiniteRepresentation.IsContinuous) ∧
      UnitaryBlockPairs h w hw r L X pair

end Langlands.Endoscopy.GenericIntertwining
