import Langlands.Endoscopy.CoTempered.StarMiddleInduction

/-! # The geometric filtration with the explicit middle induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient StarGeometricProjection
universe t v k i g r o w u

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} {n : ℕ}

/-- Topological conditions for exact and admissibility-preserving induction. -/
def TableLevi.InductionTopology {B : PacketTable.{t,v,k,i,g,r,o} K} {H H' : B.C.G}
    (L : TableLevi B E H H' n) : Prop :=
  IsClosed (L.P : Set (B.Y.group H).X) ∧ Continuous L.decomp.projection ∧
    CompactSpace (Induction.LeftQuotient L.P)

/-- The two outside grades and, when a lower parabolic exists, the actual
induction of its Jacquet module. All further grades vanish. -/
def StarGeometricProjection.InducedGrades
    {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
    [IsTopologicalGroup (GeneralLinear (D.rank ρ) E)] (L : TableLevi B E H H' (D.rank ρ))
    (R : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ) E)) (τ θ : B.S.Irr H') : Prop :=
  let Y := D.seg ρ d
  let I := TableLevi.induced.{t,v,k,i,g,max u r,o,u} L Y τ
  ∃ (l : ℕ) (s : ObjectRepFiltration (jacquet L I).obj l) (i j : Fin l), i ≠ j ∧
    Nonempty ((s.gradedRepresentation i).ρ.Equiv (tensor L Y ((B.Y.group H').model τ))) ∧
    Nonempty ((s.gradedRepresentation j).ρ.Equiv (tensor L R ((B.Y.group H').model θ))) ∧
    (((∀ N, D.levi H' (D.rank ρ) N = none) ∧
      ∀ k, k ≠ i → k ≠ j → Subsingleton (s.gradedRepresentation k)) ∨
    ∃ (M : B.C.G) (P : TableLevi B E H' M (D.rank ρ)) (p : Fin l),
      D.levi H' (D.rank ρ) M = some P ∧ p ≠ i ∧ p ≠ j ∧
      Nonempty (((P.middleFunctor L Y).obj (jacquet P ((B.Y.group H').model τ))).representation.Equiv
        (s.gradedRepresentation p).ρ) ∧
      ∀ k, k ≠ i → k ≠ j → k ≠ p → Subsingleton (s.gradedRepresentation k))

/-- The explicit grades imply the full list of factors, with the same reflected label. -/
def StarMiddleImageStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
      {H H' : B.C.G} (L : TableLevi B E H H' (D.rank ρ))
      (R : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ) E)) (τ θ : B.S.Irr H'),
      (D.seg ρ d).IsAdmissible → (D.seg ρ d).IsIrreducible → R.IsIrreducible →
      TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ d → D.levi H (D.rank ρ) H' = some L →
      (∀ A C P, D.levi A (D.rank ρ) C = some P → P.InductionTopology) →
      (∀ C P, D.levi H' (D.rank ρ) C = some P →
        (jacquet P ((B.Y.group H').model τ)).IsAdmissible) →
      ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
      InducedGrades.{t,v,k,i,g,r,o,w,u} D ρ d L R τ θ →
      (TableLevi.induced.{t,v,k,i,g,max u r,o,u} L (D.seg ρ d) τ).IsAdmissible ∧
      Refined.{t,v,k,i,g,max u r,o,w,u} D ρ d L R τ θ

end Langlands.Endoscopy.CoTempered
