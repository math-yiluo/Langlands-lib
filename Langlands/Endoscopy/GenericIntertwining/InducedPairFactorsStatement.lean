import Langlands.LocalFactor.CommonClosureGammaAnalytic
import Langlands.WeilDeligne.Induction
import Langlands.WeilDeligne.Restriction

/-! # Weil–Deligne determinants under induction for restriction of scalars -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureWeilDeligne

universe u v

/-- Induction on the nested Weil subgroups with the actual norm-scaled
monodromy. Both covariance characters are restrictions of the base norm. -/
def inducedPair {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E L : Extension F)
    (h : E.field ≤ L.field) (A : Pair.{u,v} F L) : Pair.{u,v} F E :=
  WeilDeligneRepresentation.induce (ν := (normCharacter F E).toMonoidHom)
    ((weilSubgroup F L).subgroupOf (weilSubgroup F E))
    (WeilDeligneRepresentation.restrict (nestedWeilEquiv F E L h).toMonoidHom A)

/-- The Euler denominator on the inertia-fixed monodromy kernel. -/
def pairDenominator {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    (A : Pair.{u,v} F E) (Φ : GeometricFrobenius F E) : ℂ → ℂ :=
  spectralDenominator (WeilDeligne.kernelOperator A (inertia F E) Φ.val)
    (residueCardinality F E) (residueCardinality_pos F E)

/-- Induction preserves the Euler denominators of a pair and its dual, and
also the full invariant-quotient determinant in the epsilon correction. -/
def InducedPairFactors : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E L : Extension F)
    (h : E.field ≤ L.field) (A : Pair.{u,v} F L), A.toFiniteRepresentation.IsContinuous →
    ∀ (Φ : GeometricFrobenius F E) (Ψ : GeometricFrobenius F L) (s : ℂ),
      let B := inducedPair F E L h A
      pairDenominator F E B Φ s = pairDenominator F L A Ψ s ∧
      pairDenominator F E (WeilDeligneRepresentation.dual B) Φ s =
        pairDenominator F L (WeilDeligneRepresentation.dual A) Ψ s ∧
      quotientValue F E B Φ s = quotientValue F L A Ψ s

end Langlands.Endoscopy.GenericIntertwining
