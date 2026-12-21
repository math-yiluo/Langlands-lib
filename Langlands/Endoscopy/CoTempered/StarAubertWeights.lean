import Langlands.Endoscopy.CoTempered.StarSwap
import Langlands.Endoscopy.Classification.LocalAubertSign

/-! # Identifying the Weil labels of Aubert weight strings -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter
universe u g r i o w t v k s

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K}

/-- The trace per Arthur weight on restriction to the Weil group. -/
def starBaseTrace (B : PacketTable.{t,v,k,i,g,r,o} K) (x : Key K) (j : (B.P x).I) :
    x.G.Weil → ℂ :=
  fun w => Matrix.trace ((B.block x.G x.field_eq ((B.P x).block j)).val ((w,1),1)).val /
    B.C.arthurDim ((B.P x).block j)

/-- The bases of the weight strings distinguish precisely the underlying
Weil characters of the good blocks. -/
def StarReadsBases {I : InfinitesimalData.{t,v,k,s} B.C} {U : B.AubertRow I x}
    (D : U.Bases) : Prop :=
  ∀ j k, D.base j = D.base k ↔ starBaseTrace B x j = starBaseTrace B x k

/-- Label the weight strings compatibly with the given Weil labeling, even
when the same base occurs in strings of several lengths. -/
def StarAubertWeightsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {W : Type w} {X : StarCaseData.{u,g,r,i,o,w} W} {T : StarKeyData X.D B p}
    (R : StarCaseRealization X T) {I : InfinitesimalData.{t,v,k,s} B.C}
    {U : B.AubertRow I p.residual} (D : U.Bases), StarReadsBases D → Nonempty (W ↪ I.Class) →
    ∃ b : W ↪ I.Class, (∀ j, b (R.label j) = D.base j) ∧
      (∀ j, I.dual (b (R.label j)) = b (R.label j)) ∧
      ∀ j, ¬Even (B.C.arthurDim ((B.P p.residual).block j)) →
        (U.weights j).middle = {b (R.label j)}

end Langlands.Endoscopy.CoTempered
