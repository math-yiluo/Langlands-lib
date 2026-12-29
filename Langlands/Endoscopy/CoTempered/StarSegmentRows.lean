import Langlands.Endoscopy.CoTempered.StarSegmentActions
import Langlands.Endoscopy.CoTempered.StarSegmentCuts
import Langlands.Endoscopy.CoTempered.StarHeadPair
import Langlands.Endoscopy.CoTempered.StarSupportDerivative

/-! # Segment rows from the two endpoint charts -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear ECR
open StarTableQuotient StarHeadPair StarLinearSegment PadicField.TopologicalData
universe t v k i g r o w u

namespace StarSegmentRows
variable {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} {T : F.TopologicalData}

/-- Delete the last member at the ordinary end and the first at the reflected end. -/
def rest (Δ : Segment.{r,u} T) (ordinary : Bool) (h : 1 < Δ.length) : Segment.{r,u} T :=
  if ordinary then Δ.initial (Δ.length-1) (by omega) else Δ.terminal 1 h

/-- A condition on the two block coordinates, independent of the representation.
At length one use the whole linear group and a trivial residual coordinate. -/
def Chart (T : F.TopologicalData) (ordinary : Bool) {m l : ℕ} :
    letI := T.topology
    (GeneralLinear m F.Carrier ≃ₜ* GeneralLinear m F.Carrier) →
    ∀ (_U M : Subgroup (GeneralLinear (m*l) F.Carrier)),
    (M →* GeneralLinear m F.Carrier × GeneralLinear (m*(l-1)) F.Carrier) → Prop :=
  letI := T.topology
  fun a U M f => ∀ (Δ : Segment.{r,u} T), Δ.rank = m → Δ.length = l →
    ∀ d : m*l = Δ.degree,
    (Δ.length = 1 → ∃ e, PointChart T e (if ordinary then ContinuousMulEquiv.refl _ else a) U M f) ∧
    ∀ h : 1 < Δ.length,
      if ordinary then ∃ e j, LastChart Δ d (Δ.length-1) (Nat.sub_pos_of_lt h)
        (Nat.sub_lt (Nat.zero_lt_of_lt h) Nat.one_pos) e j U M f
      else ∃ e j, FirstChart Δ d 1 Nat.one_pos h e j a U M f

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w}

/-- A residual test can forget the endpoint, keep the input at length one,
or use the specified head of the remaining segment. -/
def TestFor (T : F.TopologicalData) :
    letI := T.topology
    ∀ (_D : TableJacquetData B F.Carrier W) (_ρ : W) (_l : ℕ),
    Segment.{max g r,u} T → Bool → Test B → Prop :=
  letI := T.topology
  fun D ρ l Δ ordinary C => C = unused B ∨ (Δ.length = 1 ∧ C = unchanged B) ∨
    ∃ (h : 1 < Δ.length)
      (Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (l-1)) F.Carrier)),
      Realizes T (rest Δ ordinary h) Y ∧ C = bySegment.{t,v,k,i,g,max u r,o,w,u} D Y

/-- Transport of the residual label at an endpoint orbit. For a proper split
compare the two inductions for any irreducible linear factor. -/
def End (T : F.TopologicalData) :
    letI := T.topology
    ∀ (D : TableJacquetData B F.Carrier W) (ρ : W) (l : ℕ),
    (GeneralLinear (D.rank ρ) F.Carrier ≃ₜ* GeneralLinear (D.rank ρ) F.Carrier) → Bool →
    ∀ {G H R : B.C.G}, TableLevi B F.Carrier G H (D.rank ρ * l) →
      TableLevi B F.Carrier G R (D.rank ρ) → B.S.Irr H → (B.Y.group G).X → Prop :=
  letI := T.topology
  fun D ρ l a ordinary {_G H R} L P b w =>
    ∃ (N : TableLevi B F.Carrier R H (D.rank ρ * (l-1))) (E : L.SegmentEnd P N w) (b' : B.S.Irr H),
      N.InductionTopology ∧
      Nonempty (Representation.Equiv ((B.Y.group H).model b).representation
        (((B.Y.group H).model b').representation.comp E.a)) ∧
      Chart.{max g r,u} T ordinary (l := l) a E.U E.M E.coord ∧
      (l = 1 → ∃ Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (l-1)) F.Carrier),
        Module.finrank ℂ Y = 1 ∧
        unchanged B H b R (TableLevi.induced.{t,v,k,i,g,max u r,o,u} N Y b')) ∧
      (1 < l → ∀ Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (l-1)) F.Carrier),
        Y.IsIrreducible →
        let X := TableLevi.induced.{t,v,k,i,g,max u r,o,u} N Y b'
        unused B H b R X ∧ bySegment.{t,v,k,i,g,max u r,o,w,u} D Y H b R X)

/-- Orbit positions for a GL factor of length `l`. The ambient support
geometry supplies the hypotheses at the parabolics of rank `D.rank ρ`. -/
def Positions (T : F.TopologicalData) :
    letI := T.topology
    ∀ (D : TableJacquetData B F.Carrier W) (ρ : W) (_l : ℕ),
    (GeneralLinear (D.rank ρ) F.Carrier ≃ₜ* GeneralLinear (D.rank ρ) F.Carrier) → Prop :=
  letI := T.topology
  fun D ρ l a => ∀ H, ∃ (G : B.C.G) (L : TableLevi B F.Carrier G H (D.rank ρ * l)),
    D.levi G (D.rank ρ * l) H = some L ∧ SigmaCompactSpace (B.Y.group G).X ∧
    L.InductionTopology ∧ Jacquet.Localization.IsLimitOfCompactSubgroups L.U ∧
    (∀ S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * l) F.Carrier),
      S.IsIrreducible → ∀ b,
      let X := TableLevi.induced.{t,v,k,i,g,max u r,o,u} L S b
      X.IsAdmissible ∧ X.HasFiniteLength) ∧
    ∃ (R : B.C.G) (P : TableLevi B F.Carrier G R (D.rank ρ)),
      D.levi G (D.rank ρ) R = some P ∧
      ∃ (n : ℕ) (s : Geometric.OrderedDoubleCosets L.P P.P n) (i j : Fin n), i ≠ j ∧
        (∀ b, End.{t,v,k,i,g,r,o,w,u} T D ρ l a true L P b (s.representative i)) ∧
        (∀ b, End.{t,v,k,i,g,r,o,w,u} T D ρ l a false L P b (s.representative j)) ∧
        (((∀ M, D.levi H (D.rank ρ) M = none) ∧
          ∀ k, k ≠ i → k ≠ j →
            TableLevi.SegmentCut.{t,v,k,i,g,max u r,o,u} L P (s.representative k)) ∨
          ∃ (M : B.C.G) (Q : TableLevi B F.Carrier H M (D.rank ρ))
            (N : TableLevi B F.Carrier R M (D.rank ρ * l)) (z : Fin n),
            z ≠ i ∧ z ≠ j ∧ D.levi H (D.rank ρ) M = some Q ∧
            D.levi R (D.rank ρ * l) M = some N ∧ N.InductionTopology ∧
            Nonempty (L.Exchange P Q N (s.representative z)) ∧
            ∀ k, k ≠ i → k ≠ j → k ≠ z →
              TableLevi.SegmentCut.{t,v,k,i,g,max u r,o,u} L P (s.representative k))

end StarSegmentRows
open StarSegmentRows

/-- Obtain both actions and residual tests of a head row from the ordered
orbit geometry and actual GL segment models. -/
def StarSegmentRowsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K}
    {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (T : F.TopologicalData),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B F.Carrier W) (ρ : W) (l p q : ℕ)
      (a : GeneralLinear (D.rank ρ) F.Carrier ≃ₜ* GeneralLinear (D.rank ρ) F.Carrier)
      (Δ : Segment.{max g r,u} T)
      (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * l) F.Carrier)) (U Z : Test B),
    Δ.rank = D.rank ρ → Δ.length = l → Sides Δ S (D.seg ρ p) (SmoothRep.pullback a (D.seg ρ q)) →
    D.SupportGeometry ρ a → Positions.{t,v,k,i,g,r,o,w,u} T D ρ l a →
    TestFor.{t,v,k,i,g,r,o,w,u} T D ρ l Δ true U → TestFor.{t,v,k,i,g,r,o,w,u} T D ρ l Δ false Z →
    TableJacquetData.HeadRows.{t,v,k,i,g,r,o,w,u} T D ρ l p q S U Z

end Langlands.Endoscopy.CoTempered
