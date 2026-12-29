import Langlands.Endoscopy.Classification.LateComparison
import Langlands.Endoscopy.Classification.LateTraceSeries

/-! # Selected trace series at the distinguished place -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
universe u v w i g r o a e j z b n

/-- Finite realization of the selected unordered sums using only terms
which occur with positive weight in the respective series. -/
def LateDiscreteSeriesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} (F : D.Fibre.{u,v,w,i,g,r,o,a,e,j,z} x)
    [(B.group x).haar.Regular] [(B.group x).haar.IsMulRightInvariant],
    0 < x.G.degree → F.Extracted →
    ∀ {I : Type n} (π : I → (B.group x).DiscreteTerm.{g,r,b}) (w : F.dual → I → ℝ),
      (∀ ξ s, 0 ≤ w ξ s) →
      (∀ ξ f, HasSum (fun s => (w ξ s : ℂ) * (B.group x).theta (π s).label f.val)
        (F.R.main f (F.R.chosen ξ))) →
      F.Discrete.{u,v,w,i,g,r,o,a,e,j,z,b} ∧
      ∀ ξ, ∃ (m : ℕ) (k : Fin m → I) (c : Fin m → ℝ),
        (∀ l, 0 < w ξ (k l) ∧ 0 < c l) ∧
        Function.Injective (fun l => (B.group x).restrictionLabel (π (k l)).label) ∧
        ∀ f, F.R.main f (F.R.chosen ξ) =
          ∑ l, (c l : ℂ) * (B.group x).theta (π (k l)).label f.val

end Langlands.Endoscopy.Classification
