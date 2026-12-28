import Langlands.Endoscopy.CoTempered.StarSegmentExchange
import Langlands.Endoscopy.CoTempered.StarSegmentEnd
import Langlands.Endoscopy.CoTempered.StarSegmentFiltration
import Langlands.Representation.Classification.SegmentHeadJacquetStatement

/-! # Geometric support data for the segment filtration -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient MixedProductTensor
universe t v k i g r o w u

namespace TableLevi
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {G H R : B.C.G} {n m : ℕ} (L : TableLevi B E G H n) (P : TableLevi B E G R m)

/-- A GL cut invisible to a segment of cuspidal rank `m`, together with
the projection condition on the parabolic intersection. -/
def SegmentCut (w : (B.Y.group G).X) : Prop :=
  (∀ x : P.P, w⁻¹ * (x : (B.Y.group G).X) * w ∈ L.P →
    w⁻¹ * ((P.decomp.projection x : P.M) : (B.Y.group G).X) * w ∈ L.P) ∧
  ∃ (l : ℕ) (hl : 0 < l) (hn : l < n) (a : GeneralLinear n E), ¬ m ∣ l ∧
    ∀ x ∈ (BlockShape.ofPair (n-l) l (Nat.sub_pos_of_lt hn) hl (Nat.sub_add_cancel hn.le)).conjugateUnipotent a,
      w * (L.equiv.symm (x,1) : (B.Y.group G).X) * w⁻¹ ∈ P.U

/-- The GL Jacquet tensor, residual transport and constituent vector for one end. -/
def SegmentSide [LocallyCompactSpace (GeneralLinear n E)] [NonarchimedeanGroup (GeneralLinear n E)]
    (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (b : B.S.Irr H) (w : (B.Y.group G).X)
    (Z : SmoothRep.{0,u,max g r} ℂ (GeneralLinear m E)) (v : TableIrr B →₀ ℕ) : Prop :=
  ∃ (l : ℕ) (N : TableLevi B E R H l) (T : L.SegmentEnd P N w)
    (Y : SmoothRep.{0,u,max g r} ℂ (GeneralLinear l E)) (b' : B.S.Irr H),
    N.InductionTopology ∧ StarConstituents (N.induced Y b') v ∧
    Nonempty (Representation.Equiv ((B.Y.group H).model b).representation
      (((B.Y.group H).model b').representation.comp T.a)) ∧
    Nonempty (((normalizedJacquetFunctor T.U T.M T.closed T.norm).obj S).representation.Equiv
      ((external Z.representation Y.representation).comp T.coord))

end TableLevi

/-- Orbit positions and linear input for a segment Jacquet calculation. -/
def TableJacquetData.SegmentPositions {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {W : Type w} (D : TableJacquetData B E W)
    (ρ : W) (l p q : ℕ) (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ * l) E))
    (U Z : TableIrr B → TableIrr B →₀ ℕ) [LocallyCompactSpace (GeneralLinear (D.rank ρ * l) E)]
    [NonarchimedeanGroup (GeneralLinear (D.rank ρ * l) E)] : Prop :=
  ∀ (H : B.C.G) (b : B.S.Irr H),
    ∃ (G : B.C.G) (L : TableLevi B E G H (D.rank ρ * l)),
      D.levi G (D.rank ρ * l) H = some L ∧ SigmaCompactSpace (B.Y.group G).X ∧
      L.InductionTopology ∧ Jacquet.Localization.IsLimitOfCompactSubgroups L.U ∧
      ∃ (R : B.C.G) (P : TableLevi B E G R (D.rank ρ)),
        D.levi G (D.rank ρ) R = some P ∧ P.InductionTopology ∧
        Jacquet.Localization.IsLimitOfCompactSubgroups P.U ∧
        ∃ (a : ℕ) (s : Geometric.OrderedDoubleCosets L.P P.P a) (i j : Fin a),
          i ≠ j ∧ L.SegmentSide P S b (s.representative i) (D.seg ρ p) (U ⟨H,b⟩) ∧
          L.SegmentSide P S b (s.representative j) (D.seg ρ q) (Z ⟨H,b⟩) ∧
          (((∀ M, D.levi H (D.rank ρ) M = none) ∧
            ∀ k, k ≠ i → k ≠ j → L.SegmentCut P (s.representative k)) ∨
            ∃ (M : B.C.G) (Q : TableLevi B E H M (D.rank ρ)) (N : TableLevi B E R M (D.rank ρ * l))
              (z : Fin a), z ≠ i ∧ z ≠ j ∧ D.levi H (D.rank ρ) M = some Q ∧
              D.levi R (D.rank ρ * l) M = some N ∧ N.InductionTopology ∧
              Jacquet.Localization.IsLimitOfCompactSubgroups Q.U ∧
              (jacquet Q ((B.Y.group H).model b)).IsAdmissible ∧
              Nonempty (L.Exchange P Q N (s.representative z)) ∧
              ∀ k, k ≠ i → k ≠ j → k ≠ z → L.SegmentCut P (s.representative k))

/-- From the double coset data and the vanishing of nondivisible cuts,
construct the support filtration with its endpoint and middle grades. -/
def StarSegmentSupportStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (F : LocalFieldData E),
    letI := F.topology
    letI := F.valuativeRel
    letI := F.localField
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) (l p q : ℕ)
      (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * l) E))
      (U Z : TableIrr B → TableIrr B →₀ ℕ),
      let n := D.rank ρ * l
      letI := LocalFieldTopology.generalLinear_nonarchimedean E n
      letI := LocalFieldTopology.generalLinear_locallyCompactSpace E n
      (∃ jac, D.Actual jac) →
      (∀ (k : ℕ) (hk : 0 < k) (hn : k < n), ¬ D.rank ρ ∣ k →
        Subsingleton (Jacquet.Coinvariants S.representation
          ((BlockShape.ofPair (n-k) k (Nat.sub_pos_of_lt hn) hk (Nat.sub_add_cancel hn.le)).unipotentSubgroup E))) →
      TableJacquetData.SegmentPositions.{t,v,k,i,g,max u r,o,w,u} D ρ l p q S U Z →
      TableJacquetData.SegmentFiltration.{t,v,k,i,g,max u r,o,w,u} D ρ l p q S U Z

end Langlands.Endoscopy.CoTempered
