import Langlands.Endoscopy.CoTempered.StarPairColumn
import Langlands.Representation.Filtration.MultiplicityStatement

/-! # Realized pair columns from Jordan–Hölder multiplicities of induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Finsupp
open scoped Classical
universe t v k i g r o a w

/-- The actual induction operator on the residual occurrences of a
presentation, extended by zero outside the specified target group. -/
def StarPairColumn.Multiplicities {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} (O : J.Operators)
    (A : Module.End ℕ (TableIrr B →₀ ℕ)) {x : Key K} (p : B.Presentation x) : Prop :=
  ∀ j : (B.packet p.residual).Occ,
    let c := (B.packet p.residual).toSupport j
    let v := A (single (tableFiber B (B.P p.residual).group c.val) 1)
    (∀ b : B.S.Irr (B.P x).group, HasJordanHolderMultiplicity (Rep.of (O.ind p c))
      ((B.group x).model b).obj (v (tableFiber B (B.P x).group b))) ∧
    ∀ z : TableIrr B, z.1 ≠ (B.P x).group → v z = 0

/-- A compatible presentation with a specified list of inserted labels
and the actual induction operator supplies a realized column. -/
def StarPairMultiplicityStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} (M : TableLabels B W)
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} (O : J.Operators)
    (A : Module.End ℕ (TableIrr B →₀ ℕ)) (extra : Multiset (W × ℕ))
    (x : Key K) (p : B.Presentation x),
    O.Compatible x → MixedTable.Fiber M p.residual → MixedTable.Fiber M x →
    (∀ j, M.label x (p.keep j) = M.label p.residual j) →
    Finset.univ.val.map (fun z => M.label x (p.places (.inr z))) = extra →
    StarPairColumn.Multiplicities O A p → ∃ C : StarPairColumn.Column O M A extra x, C.p = p

end Langlands.Endoscopy.CoTempered
