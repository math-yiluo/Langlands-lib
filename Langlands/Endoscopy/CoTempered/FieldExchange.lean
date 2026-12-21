import Langlands.Endoscopy.CoTempered.StarField
import Langlands.Endoscopy.CoTempered.SwapLabels

/-! # Exchange of the special linear factors in common field coordinates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure
universe u t v k i g r o

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V}

/-- The field representative at `d` has the swapped class of `b`. -/
def StarFieldModels.Swapped (M : StarFieldModels P B) (b d : B.C.Block) : Prop :=
  (⟨B.C.dim d, aClassOf (M.rep d)⟩ : Σ n, AClass nonarchimedean (weilSubgroup P.F P.E) n) =
    ⟨B.C.dim b, aClassOf (swapRep (M.rep b))⟩

/-- The closure condition on the field representations induces a unique
permutation that exchanges the character arguments at every key. -/
def FieldExchangeStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V}
    (M : StarFieldModels P B) (_A : PacketCoordinates B),
    (∀ b, ∃ d, M.Swapped b d) →
    ∃ s : Equiv.Perm B.C.Block, (∀ b, M.Swapped b (s b)) ∧ Function.Involutive s ∧
      (∀ x, ExchangesAt B x s) ∧ ∀ r : Equiv.Perm B.C.Block, (∀ x, ExchangesAt B x r) → r = s

end Langlands.Endoscopy.CoTempered
