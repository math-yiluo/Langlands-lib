import Langlands.Endoscopy.CoTempered.StarInducedColumns
import Langlands.Endoscopy.CoTempered.StarMiddleSeries

/-! # The middle grade for arbitrary inducing rank -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open CategoryTheory Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient StarGeometricProjection
universe t v k i g r o w u

namespace TableJacquetData
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W) (ρ : W) {G H R : B.C.G}
    (L : TableLevi B E G R (D.rank ρ)) (b : B.S.Irr H)

/-- The lower Jacquet module is sent to the specified grade by an exact
functor. On simple factors this functor preserves the GL action and induces
the residual representation by `S`, possibly at a different GL rank. -/
def SegmentImage {n : ℕ} (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E))
    (C : Rep.{max g r} ℂ L.M) : Prop :=
  ∃ (M : B.C.G) (P : TableLevi B E H M (D.rank ρ)) (N : TableLevi B E R M n),
    D.levi H (D.rank ρ) M = some P ∧ D.levi R n M = some N ∧
    Jacquet.Localization.IsLimitOfCompactSubgroups P.U ∧
    let J := jacquet P ((B.Y.group H).model b)
    J.HasFiniteLength ∧ J.IsAdmissible ∧
    ∃ F : SmoothRep.{0,g,max g r} ℂ P.M ⥤ SmoothRep.{0,g,max g r} ℂ L.M,
      F.PreservesZeroMorphisms ∧ Derivative.Mirabolic.MapsShortExactIntertwiners F ∧
      Nonempty ((F.obj J).representation.Equiv C.ρ) ∧
      ∀ (Z : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E)) (q : B.S.Irr M),
        Z.IsAdmissible → Z.IsIrreducible →
        let X := (P.tensorLeft Z).obj ((B.Y.group M).model q)
        SmoothRep.IsSubquotient X J →
          Nonempty ((F.obj X).representation.Equiv (tensor L Z (N.induced S q)))

/-- The list of simple factors of the grade, with residual vectors given
by the induction operator on the corresponding lower Jacquet blocks. -/
def SegmentBlocks (A : Module.End ℕ (TableIrr B →₀ ℕ)) (C : Rep.{max g r} ℂ L.M) : Prop :=
  ∃ (m : ℕ) (Z : Fin m → SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E))
      (v : Fin m → TableIrr B →₀ ℕ), D.Expansion ρ ((B.Y.group H).model b) Z v ∧
    ∃ (d : Fin m → ℕ) (a : ∀ j, Fin (d j) → B.S.Irr R),
      (∀ j, A (v j) = ∑ t, Finsupp.single (tableFiber B R (a j t)) 1) ∧
      ListsFactors C (fun y : Σ j, Fin (d j) =>
        Rep.of (tensor L (Z y.1) ((B.Y.group R).model (a y.1 y.2))))

end TableJacquetData

/-- The middle grade has the required block expansion. -/
def StarSegmentMiddleStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) {G H R : B.C.G}
      (L : TableLevi B E G R (D.rank ρ)) (b : B.S.Irr H) {n : ℕ}
      (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E))
      (A : Module.End ℕ (TableIrr B →₀ ℕ)) (C : Rep.{max g r} ℂ L.M),
      D.InducedColumns S A → D.SegmentImage ρ L b S C → D.SegmentBlocks ρ L b A C

end Langlands.Endoscopy.CoTempered
