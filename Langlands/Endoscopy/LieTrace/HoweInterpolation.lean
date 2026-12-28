import Langlands.Endoscopy.LieTrace.ColumnSpan

/-! # Finite interpolation at a fixed period -/

namespace Langlands.Endoscopy.LieTrace
open HarmonicAnalysis Classical
universe u v

/-- A finite set of rows with dual tests reconstructs all the rows on tests
of the given period. The chosen rows belong to the original index set. -/
def HoweInterpolationStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [TopologicalSpace V] {I : Type v}
    (D : I → Module.Dual ℂ (SchwartzBruhat V)), HoweFinite D →
    ∀ L : AddSubgroup V, IsOpen (L : Set V) →
    ∃ (κ : Type v) (_ : Fintype κ) (a : κ → I) (b : κ → latticeInvariantTests L),
      Function.Injective a ∧
      (∀ j k, D (a j) (b k) = if j = k then 1 else 0) ∧
      ∀ (i : I) (f : SchwartzBruhat V), f ∈ latticeInvariantTests L →
        D i f = ∑ j, D (a j) f * D i (b j)

end Langlands.Endoscopy.LieTrace
