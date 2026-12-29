import Langlands.Endoscopy.TwistedAubert.CuspidalReversal
import Langlands.Endoscopy.CoTempered.MixedOrderedModel
import Langlands.Endoscopy.CoTempered.MixedTadicLabels

/-! # Cuspidal quotients for two transposed GL rectangles -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open GeneralLinear Langlands.Classification TwistedAubert

universe u v

/-- The intertwining space is spanned by a surjective map. -/
def SpanningQuotient {G : Type u} [Group G] [TopologicalSpace G]
    (A B : SmoothRep.{0,u,v} ℂ G) : Prop :=
  ∃ q : A.representation.IntertwiningMap B.representation, Function.Surjective q ∧
    ∀ f : A.representation.IntertwiningMap B.representation, ∃ c : ℂ, f = c • q

/-- For the labels `a(2,a)` and `a(a,2)` on a common unitary cuspidal line, there is
one word giving spanning quotients onto the first ordered model and, after reversal,
onto both the second ordered model and its irreducible head. -/
def RectangleQuotientsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {n a : ℕ} (_hn : 0 < n) (ha : 0 < a),
    let D := E.canonicalTopologicalData
    letI := D.topology
    ∀ (ρ : D.CuspidalDatum.{max u v,u}), ρ.IsUnitary →
    let M := tadicMultisegment ρ 2 a ha
    let N := tadicMultisegment ρ a 2 (by decide)
    ∀ X Y : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier),
      M.IsLanglandsHead X → N.IsLanglandsHead Y →
      ∃ (W : CuspidalWord.{u,v} D n (a+a))
        (A B : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)),
        (List.ofFn W.label : Multiset _) = M.cuspidalContent ∧
        (∀ i, ∃ s : ℝ, W.label i = ρ.twist s ∧ W.label i.rev = ρ.twist (-s)) ∧
        OrderedModel M A ∧ OrderedModel N B ∧ SpanningQuotient W.induced A ∧
        SpanningQuotient W.reverse.induced B ∧ SpanningQuotient W.reverse.induced Y

end Langlands.Endoscopy.CoTempered.MixedOperators
