import Langlands.GroupScheme.Rational.QuasiSplitInnerForm

/-! # Statement: the quasi-split model of an inner-form presentation is unique -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- **Uniqueness of the quasi-split inner form over a field** (Conrad, *Reductive group schemes*
(2014), Proposition 7.2.12, over a field). Let `G` and `G'` be isomorphic connected reductive
groups over a field `k`, with quasi-split inner-form presentations `q` of `G` and `q'` of `G'`.
Then the quasi-split models `q.model` and `q'.model` are isomorphic. -/
def QuasiSplitInnerFormModelUniqueStatement : Prop :=
  ∀ {k : Type u} [Field k] {G G' : GroupScheme (Spec (CommRingCat.of k))},
    IsConnectedReductive G → Nonempty (G ≅ G') →
    ∀ (q : QuasiSplitInnerForm G) (q' : QuasiSplitInnerForm G'), Nonempty (q.model ≅ q'.model)

end Langlands.GroupScheme
