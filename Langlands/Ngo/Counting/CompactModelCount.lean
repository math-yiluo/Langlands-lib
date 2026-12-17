import Langlands.Ngo.Counting.GeometricCompact
import WeilConjectures.TraceFormula.BaseChange.LowerShriek
import WeilConjectures.TraceFormula.Statement

/-! # Twisted point count in terms of geometric proper pullback -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Counting

universe u

/-- The alternating linear trace of proper pullback on geometric compact supports. -/
def compactTrace (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {Y : Over (Spec (.of K))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] (f : Y ⟶ Y) [IsProper f.left] : PadicAlgCl ℓ :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl ℓ) _ (compactMap ℓ i f)

/-- Degree one of the finite-order twisted point formula, with the operator
written as proper pullback by the twisted model Frobenius. -/
def CompactModelCountStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (e : X ≅ X), (∃ m > 0, e.pow m = Iso.refl X) →
    compactTrace ℓ (baseChangeModelFrobenius (AlgebraicClosure k) X 1 e.hom) =
      (Nat.card (frobeniusFixedPoints e 1) : PadicAlgCl ℓ)

end Langlands.Ngo.Counting
