import Langlands.Endoscopy.CoTempered.StarHeadRestriction
import Langlands.Endoscopy.CoTempered.StarSegmentSupport
import Langlands.LocalField.PadicBridge

/-! # Unprojected Jacquet series of a segment head -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient MixedProductTensor
universe t v k i g r o w u

/-- An endpoint orbit and residual induction with the indicated constituent
vector. The test `C` specifies the linear action on the source Levi. -/
def TableLevi.FactorSide {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {G H R : B.C.G} {n m : ℕ} (L : TableLevi B E G H n) (P : TableLevi B E G R m)
    (C : ∀ (_U M : Subgroup (GeneralLinear n E)), Rep.{max g r} ℂ M → Prop)
    (b : B.S.Irr H) (w : (B.Y.group G).X)
    (Z : SmoothRep.{0,u,max g r} ℂ (GeneralLinear m E)) (v : TableIrr B →₀ ℕ) : Prop :=
  ∃ (l : ℕ) (N : TableLevi B E R H l) (T : L.SegmentEnd P N w)
    (Y : SmoothRep.{0,u,max g r} ℂ (GeneralLinear l E)) (b' : B.S.Irr H),
    N.InductionTopology ∧ StarConstituents (N.induced Y b') v ∧
    Nonempty (Representation.Equiv ((B.Y.group H).model b).representation
      (((B.Y.group H).model b').representation.comp T.a)) ∧
    C T.U T.M (Rep.of ((external Z.representation Y.representation).comp T.coord))

/-- Double coset data with a linear action test on each of the two end orbits. -/
def TableJacquetData.FactorPositions {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {W : Type w} (D : TableJacquetData B E W)
    (ρ : W) (l p q : ℕ)
    (C : ∀ (_U M : Subgroup (GeneralLinear (D.rank ρ * l) E)), Rep.{max g r} ℂ M → Prop)
    (U Z : TableIrr B → TableIrr B →₀ ℕ) : Prop :=
  ∀ (H : B.C.G) (b : B.S.Irr H),
    ∃ (G : B.C.G) (L : TableLevi B E G H (D.rank ρ * l)),
      D.levi G (D.rank ρ * l) H = some L ∧ SigmaCompactSpace (B.Y.group G).X ∧
      L.InductionTopology ∧ Jacquet.Localization.IsLimitOfCompactSubgroups L.U ∧
      ∃ (R : B.C.G) (P : TableLevi B E G R (D.rank ρ)),
        D.levi G (D.rank ρ) R = some P ∧ P.InductionTopology ∧
        Jacquet.Localization.IsLimitOfCompactSubgroups P.U ∧
        ∃ (a : ℕ) (s : Geometric.OrderedDoubleCosets L.P P.P a) (i j : Fin a),
          i ≠ j ∧ L.FactorSide P C b (s.representative i) (D.seg ρ p) (U ⟨H,b⟩) ∧
          L.FactorSide P C b (s.representative j) (D.seg ρ q) (Z ⟨H,b⟩) ∧
          (((∀ M, D.levi H (D.rank ρ) M = none) ∧
            ∀ k, k ≠ i → k ≠ j → L.SegmentCut P (s.representative k)) ∨
            ∃ (M : B.C.G) (Q : TableLevi B E H M (D.rank ρ)) (N : TableLevi B E R M (D.rank ρ * l))
              (z : Fin a), z ≠ i ∧ z ≠ j ∧ D.levi H (D.rank ρ) M = some Q ∧
              D.levi R (D.rank ρ * l) M = some N ∧ N.InductionTopology ∧
              Jacquet.Localization.IsLimitOfCompactSubgroups Q.U ∧
              (jacquet Q ((B.Y.group H).model b)).IsAdmissible ∧
              Nonempty (L.Exchange P Q N (s.representative z)) ∧
              ∀ k, k ≠ i → k ≠ j → k ≠ z → L.SegmentCut P (s.representative k))

/-- Given segment head models, double cosets and induction multiplicities,
obtain the actual two-end series with its lower Jacquet contribution. -/
def StarHeadSeriesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K}
    {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (T : F.TopologicalData),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B F.Carrier W) (ρ : W) (l p q : ℕ)
      (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * l) F.Carrier))
      (H : StarLinearSegment.Head.{u,max g r} T S (D.rank ρ))
      (A : Module.End ℕ (TableIrr B →₀ ℕ)) (U Z : TableIrr B → TableIrr B →₀ ℕ)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n F.Carrier) → Prop),
      D.SegAttached T.toLocalFieldData attached → (∃ jac, D.Actual jac) →
      TableJacquetData.InducedColumns.{t,v,k,i,g,max u r,o,w,u} D S A →
      TableJacquetData.FactorPositions.{t,v,k,i,g,max u r,o,w,u} D ρ l p q H.Action U Z →
      TableJacquetData.EndSeries.{t,v,k,i,g,max u r,o,w,u} D ρ l p q A U Z

end Langlands.Endoscopy.CoTempered
