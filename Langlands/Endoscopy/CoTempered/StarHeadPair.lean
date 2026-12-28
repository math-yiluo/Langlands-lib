import Langlands.Endoscopy.CoTempered.StarHeadSeries
import Langlands.Endoscopy.CoTempered.StarInducedColumns
import Langlands.Endoscopy.CoTempered.StarPairSeries

/-! # Induction and the two endpoint deletions of a segment -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear ECR
open StarTableQuotient MixedProductTensor
universe t v k i g r o w u

namespace StarHeadPair
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w}

/-- A condition on the residual representation at a given input label. -/
abbrev Test (B : PacketTable.{t,v,k,i,g,r,o} K) :=
  ∀ (H : B.C.G), B.S.Irr H → ∀ R : B.C.G, SmoothRep.{0,g,r} ℂ (B.Y.group R).X → Prop

/-- At an end killed by projection only finiteness and admissibility are needed. -/
def unused (B : PacketTable.{t,v,k,i,g,r,o} K) : Test B :=
  fun _ _ _ X => X.IsAdmissible ∧ X.HasFiniteLength

/-- The residual induction is equivalent to induction by a specified GL factor. -/
def bySegment (D : TableJacquetData B E W) {n : ℕ}
    (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) : Test B :=
  fun H b R X => ∃ L, D.levi R n H = some L ∧
    Nonempty ((L.induced S b).representation.Equiv X.representation)

/-- At the empty segment the input label is unchanged. -/
def unchanged (B : PacketTable.{t,v,k,i,g,r,o} K) : Test B :=
  fun H b R X => ∃ e : H = R,
    Nonempty (((B.Y.group R).model (e ▸ b)).representation.Equiv X.representation)

end StarHeadPair

/-- The endpoint orbit, with the residual induction identified before counting factors. -/
def TableLevi.HeadSide {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {G H R : B.C.G} {n m : ℕ} (L : TableLevi B E G H n) (P : TableLevi B E G R m)
    (C : ∀ (_U M : Subgroup (GeneralLinear n E)), Rep.{max g r} ℂ M → Prop)
    (b : B.S.Irr H) (w : (B.Y.group G).X)
    (Z : SmoothRep.{0,u,max g r} ℂ (GeneralLinear m E)) (P₀ : StarHeadPair.Test B) : Prop :=
  ∃ (l : ℕ) (N : TableLevi B E R H l) (T : L.SegmentEnd P N w)
    (Y : SmoothRep.{0,u,max g r} ℂ (GeneralLinear l E)) (b' : B.S.Irr H),
    N.InductionTopology ∧ P₀ H b R (N.induced Y b') ∧
    Nonempty (Representation.Equiv ((B.Y.group H).model b).representation
      (((B.Y.group H).model b').representation.comp T.a)) ∧
    C T.U T.M (Rep.of ((external Z.representation Y.representation).comp T.coord))

/-- A head and the double cosets for every input. The tests concern residual
representations and allow different choices of models for equivalent actions. -/
def TableJacquetData.HeadRows {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g u r,o} K}
    {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (T : F.TopologicalData) {W : Type w} :
    letI := T.topology
    ∀ (D : TableJacquetData B F.Carrier W) (ρ : W) (l _p _q : ℕ),
    SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * l) F.Carrier) →
    StarHeadPair.Test B → StarHeadPair.Test B → Prop :=
  letI := T.topology
  fun D ρ l p q S U Z =>
  ∃ A : StarLinearSegment.Head.{u,max g r} T S (D.rank ρ),
  ∀ (H : B.C.G) (b : B.S.Irr H),
    ∃ (G : B.C.G) (L : TableLevi B F.Carrier G H (D.rank ρ * l)),
      D.levi G (D.rank ρ * l) H = some L ∧ SigmaCompactSpace (B.Y.group G).X ∧
      (TableLevi.induced.{t,v,k,i,g,max u r,o,u} L S b).IsAdmissible ∧
      (TableLevi.induced.{t,v,k,i,g,max u r,o,u} L S b).HasFiniteLength ∧
      L.InductionTopology ∧ Jacquet.Localization.IsLimitOfCompactSubgroups L.U ∧
      ∃ (R : B.C.G) (P : TableLevi B F.Carrier G R (D.rank ρ)),
        D.levi G (D.rank ρ) R = some P ∧ P.InductionTopology ∧
        Jacquet.Localization.IsLimitOfCompactSubgroups P.U ∧
        ∃ (a : ℕ) (s : Geometric.OrderedDoubleCosets L.P P.P a) (i j : Fin a),
          i ≠ j ∧
          TableLevi.HeadSide.{t,v,k,i,g,max u r,o,u} L P A.Action b (s.representative i) (D.seg ρ p) U ∧
          TableLevi.HeadSide.{t,v,k,i,g,max u r,o,u} L P A.Action b (s.representative j) (D.seg ρ q) Z ∧
          (((∀ M, D.levi H (D.rank ρ) M = none) ∧
            ∀ k, k ≠ i → k ≠ j →
              TableLevi.SegmentCut.{t,v,k,i,g,max u r,o,u} L P (s.representative k)) ∨
            ∃ (M : B.C.G) (Q : TableLevi B F.Carrier H M (D.rank ρ)) (N : TableLevi B F.Carrier R M (D.rank ρ * l))
              (z : Fin a), z ≠ i ∧ z ≠ j ∧ D.levi H (D.rank ρ) M = some Q ∧
              D.levi R (D.rank ρ * l) M = some N ∧ N.InductionTopology ∧
              Jacquet.Localization.IsLimitOfCompactSubgroups Q.U ∧
              (jacquet Q ((B.Y.group H).model b)).IsAdmissible ∧
              Nonempty (L.Exchange P Q N (s.representative z)) ∧
              ∀ k, k ≠ i → k ≠ j → k ≠ z →
              TableLevi.SegmentCut.{t,v,k,i,g,max u r,o,u} L P (s.representative k))

open StarHeadPair TableJacquetData

/-- Construct the full, singly shortened and interior induction operators with
all four derivative rules. The optional factor `J` is absent exactly at length two. -/
def StarHeadPairStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K}
    {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (T : F.TopologicalData),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B F.Carrier W) (ρ : W) (d : ℕ)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n F.Carrier) → Prop),
    D.SegAttached T.toLocalFieldData attached → 0 < D.rank ρ → 2 ≤ d → D.Tower →
    ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
    ∀ (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * d) F.Carrier))
      (X Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (d-1)) F.Carrier))
      (J : Option (SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (d-2)) F.Carrier))),
    let rows := HeadRows.{t,v,k,i,g,r,o,w,u} T D ρ
    let induce := fun {n} => @bySegment.{t,v,k,i,g,max u r,o,w,u} _ _ _ _ B _ _ _ W D n
    let inside := J.elim (unchanged B) induce
    rows d d d S (induce X) (induce Y) →
    rows (d-1) (d-2) d X (unused B) inside →
    rows (d-1) d (d-2) Y inside (unused B) →
    J.elim (d = 2) (fun Q => d ≠ 2 ∧ rows (d-2) (d-2) (d-2) Q (unused B) (unused B)) →
    ∃ A U Z I, InducedColumns.{t,v,k,i,g,max u r,o,w,u} D S A ∧
      InducedColumns.{t,v,k,i,g,max u r,o,w,u} D X U ∧
      InducedColumns.{t,v,k,i,g,max u r,o,w,u} D Y Z ∧
      J.elim (I = LinearMap.id) (fun Q => InducedColumns.{t,v,k,i,g,max u r,o,w,u} D Q I) ∧
      PairSeries.{t,v,k,i,g,max u r,o,w,u} D ρ d A U Z I ∧ PairDerivative (jac ρ d) A U Z I ∧
      ∀ b, I (Finsupp.single b 1) ≠ 0

end Langlands.Endoscopy.CoTempered
