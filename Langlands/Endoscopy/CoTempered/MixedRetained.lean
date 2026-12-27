import Langlands.Endoscopy.CoTempered.MixedStandard
import Langlands.Endoscopy.CoTempered.MixedKeys
import Langlands.Endoscopy.CoTempered.JacquetInduction
import Langlands.Endoscopy.CoTempered.SegmentFormula

/-! # Ordinary parameter of the retained standard module in case (4c) -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedStandard
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u g r i o w t v k a l

/-- The ordinary pieces left after the mixed Jacquet step realize a parameter
of exactly the smaller residual degree. Its shape uses the same Weil family
as the original standard module. -/
def MixedRetainedStatement : Prop :=
  MixedReplacementStatement.{w} → DirectSumLStatement.{u} → InitialWeilMatchStatement.{u,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok) (C : StarChain c.X.φ₀ c.X.p₀)
    {names : MixedKeys.Names c} (P : MixedKeys.Pair c names (MixedShift.replacement c.X C id rfl rfl))
    (U : c.blocks.WeilFamily) (b : Λ) (m : HalfMultisegment Λ),
    C.CaseC → (S.deg b).val = c.X.dim C.ρ → JacquetOrdinary.OnLine c b C.ρ U.rep →
    SegmentCoordinates S c.X.D.factors.lift c.mark.ordinary.weil c.mark.ordinary.segment →
    JacquetInduction.Original.{u,g,r,i,o,w,t,v,k,a,l} c U →
    c.mark.hnt.m₀ = m + JacquetSegments.removed b C.d (C.m-1) (steps C) →
    ∃ (φ : LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) P.p.residual.G.degree)
      (Δ : Multiset (W × ℤ × ℕ)),
      Nonempty (Coordinates c C b m c.mark.hnt.τ₀ φ U.rep Δ)

#check MixedRetainedStatement
end Langlands.Endoscopy.CoTempered
