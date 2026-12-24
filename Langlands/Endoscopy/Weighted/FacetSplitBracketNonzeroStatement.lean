import Langlands.Endoscopy.Weighted.FacetSplitChart

/-! # Nonvanishing of root brackets on a split chart: statement

On a split chart over a field of characteristic at least `5`, if every pair of opposite root
vectors brackets to a nonzero multiple of the coroot tangent vector, then the bracket of the
root vectors of `a` and `b` is nonzero whenever `a + b` is a root. -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped Langlands.GroupScheme.Lie.FieldLie

universe i x y r

/-- Let `S` be a split chart over a field `k` with `5 ≤ ringChar k`. Suppose that for all
roots `a, b ∈ R` with `b = -a` the bracket `⁅X_a, X_b⁆` of the root vectors is a nonzero
multiple of the toral vector with coordinates `χ ↦ ⟨χ, a^∨⟩`. Then `⁅X_a, X_b⁆ ≠ 0` for
all `a, b, d ∈ R` whose roots satisfy `d = a + b`. -/
def SplitBracketNonzeroStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] (S : SplitChart R k),
    5 ≤ ringChar k →
    (∀ a b : R, D.datum.root b = -D.datum.root a → ∃ κ : AlgebraicClosure k, κ ≠ 0 ∧
      ⁅S.raw a, S.raw b⁆ = κ • (Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) S.G
        (AlgebraicClosure k)).symm (S.expand ((Algebra.linearMap ℤ (AlgebraicClosure k)).comp
          (D.datum.toLinearMap.flip (D.datum.coroot a)), 0))) →
    ∀ {a b d : R}, D.datum.root d = D.datum.root a + D.datum.root b →
      ⁅S.raw a, S.raw b⁆ ≠ 0

end Langlands.Endoscopy.Weighted.Facet
