import Langlands.Endoscopy.CoTempered.StarSegmentMiddle
import Langlands.Endoscopy.CoTempered.StarPairSeries
import Langlands.Endoscopy.CoTempered.StarBlockSeries

/-! # Segment induction from a geometric filtration at the cuspidal rank -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient StarGeometricProjection
universe t v k i g r o w u

/-- The endpoint grades have the specified GL actions, with residual
representations of given constituent vectors. If there is a lower Levi,
the remaining contribution is an exact image of the lower Jacquet module. -/
def TableJacquetData.SegmentFiltration {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {W : Type w} (D : TableJacquetData B E W)
    (ρ : W) (l p q : ℕ) (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ * l) E))
    (U Z : TableIrr B → TableIrr B →₀ ℕ) : Prop :=
  ∀ (H : B.C.G) (b : B.S.Irr H),
    ∃ (G : B.C.G) (L : TableLevi B E G H (D.rank ρ * l)),
      D.levi G (D.rank ρ * l) H = some L ∧ Continuous L.decomp.projection ∧
      ∃ (R : B.C.G) (P : TableLevi B E G R (D.rank ρ)),
        D.levi G (D.rank ρ) R = some P ∧ Jacquet.Localization.IsLimitOfCompactSubgroups P.U ∧
        ∃ (X Y : SmoothRep.{0,g,max g r} ℂ (B.Y.group R).X),
          StarConstituents X (U ⟨H,b⟩) ∧ StarConstituents Y (Z ⟨H,b⟩) ∧
          ∃ (a : ℕ) (s : ObjectRepFiltration (jacquet P (L.induced S b)).obj a) (i j : Fin a),
            i ≠ j ∧ Nonempty ((s.gradedRepresentation i).ρ.Equiv (tensor P (D.seg ρ p) X)) ∧
            Nonempty ((s.gradedRepresentation j).ρ.Equiv (tensor P (D.seg ρ q) Y)) ∧
            (((∀ M, D.levi H (D.rank ρ) M = none) ∧
              ∀ k, k ≠ i → k ≠ j → Subsingleton (s.gradedRepresentation k)) ∨
              ∃ z, z ≠ i ∧ z ≠ j ∧ D.SegmentImage ρ P b S (s.gradedRepresentation z) ∧
                ∀ k, k ≠ i → k ≠ j → k ≠ z → Subsingleton (s.gradedRepresentation k))

/-- Recover the unprojected Jacquet series before selecting a GL factor. -/
def StarSegmentFiltrationStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) (l p q : ℕ)
      (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ * l) E))
      (A : Module.End ℕ (TableIrr B →₀ ℕ)) (U Z : TableIrr B → TableIrr B →₀ ℕ),
      S.IsIrreducible → (D.seg ρ p).IsIrreducible → (D.seg ρ q).IsIrreducible →
      D.InducedColumns S A → D.SegmentFiltration ρ l p q S U Z → D.EndSeries ρ l p q A U Z

end Langlands.Endoscopy.CoTempered
