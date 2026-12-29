import Langlands.Endoscopy.Classification.MarkedWords

/-! # Simultaneous marking of the matrix of a positive presentation -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open HarmonicAnalysis Packet Packet.BlockProjection SimultaneousTransfer CoTempered CoTempered.OrderedResidual
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a l b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}

/-- A simultaneous marking of a model for the fixed paired operators. -/
structure MarkedModel (R : D.Operators) (p : B.Presentation x) where
  M : R.ActionAt p
  models : R.Models p M
  marking : M.Marking

namespace MarkedModel

variable (U : R.MarkedModel p)

abbrev packet := U.marking.packet

def Assigned : Prop := U.packet.Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _)

theorem distribution (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) U.packet s f = R.markedValue p s f := by
  rw [U.models.markedValue]
  exact U.marking.distribution s f

theorem unitary (hu : ∀ c : p.Class, IsUnitarizable (R.ind p c)) (k : U.packet.Occ) :
    IsUnitarizable ((B.group x).model (U.packet.label k)).representation := by
  let j := k.1
  let c := (B.packet p.residual).toSupport j
  exact (hu c).of_injective ((U.marking.split j).inc k.2)
    (Function.LeftInverse.injective (g := (U.marking.split j).proj k.2) ((U.marking.split j).retract k.2))

variable (ht : 0 < p.t)
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (R.linear.group (B.C.dim ((p.proper ht).gl j))).X]
    [SecondCountableTopology (B.group (p.proper ht).residual).X]
    (C : (p.proper ht).MatrixChart.{u,v,w,i,g,r,o,l} R.linear (R.model p))
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})

/-- Split each supported class by the matrix and mark the resulting summands
using the descended operators, before imposing any assignment at the top. -/
def of_matrix (hu : ∀ c : p.Class, IsUnitarizable (R.ind p c)) (desc : R.Descent p) :
    R.MarkedModel p := by
  let L := C.splitting ord hu
  let lists : R.Lists p := {
    summand := L.summand
    finite := L.finite
    label := L.label
    splitting := L.splitting }
  let M := (desc.models lists).choose
  exact ⟨M,(desc.models lists).choose_spec,M.marking.some⟩

include U ord in
theorem padded (s : A (B.P p.residual).I) (f : B.S.Test (B.P x).group) :
    R.markedValue p (pad p.keep s) f =
      B.S.distribution (B.P p.residual) (B.packet p.residual) s (C.residualMap f) := by
  rw [U.models.markedValue]
  exact ProperInduction.MatrixChart.action_pad.{u,v,w,i,g,r,o,l}
    (B := B) (x := x) (p := p.proper ht) (T := R.linear) (P := R.model p) U.M C ord s f

variable [∀ z, SecondCountableTopology (D.gl z).glGroup.X]
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})

include ord ind in
theorem principal (A : C.PrincipalContraction D) (hy : D.ECR1 p.residual) :
    ∀ f t, (D.L x).matching (D.L x).principal f t →
      (D.L x).extendedTheta f = B.S.distribution (B.P x) U.packet 0 t.val := by
  intro f t hm
  rw [distribution,U.models.markedValue]
  exact A.action U.M ord ind hy f t hm

/-- Padded representatives use ordinary principal descent on both sides.
The other representatives still require a comparison with the lifted word. -/
structure OrderedInput : Prop where
  padded : ∀ t, ∃ (Y : C.PrincipalDescent D t)
    (A : ReferenceChart.{u,v,w,i,g,max g r,o,a,b,c,d} D x (pad p.keep t)),
    A.Generated ∧ Y.large.KernelRows
  remaining : ∀ s, s ∉ Set.range (pad p.keep) →
    (∃ (Y : D.OrderedCuts x s) (A : ReferenceChart.{u,v,w,i,g,max g r,o,a,b,c,d} D x s),
      Geometry Y ∧ Y.KernelRows ∧ A.Generated) ∧
    ∀ f, D.OverlapTest x s f → ∃ h, (D.E x s).Matches f h ∧ (D.E x s).value h = R.markedValue p s f
  other : ∀ q : B.Presentation x, q ≠ p → 0 < q.t → ∀ (z : q.Word) f,
    let s := q.component z + (B.P x).sArthur
    D.OverlapTest x s f → R.value q z f = R.markedValue p s f

variable [∀ z, Small.{a} (D.L z).Coset]

include U ord ind in
theorem comparisons (hy : D.ECR2 p.residual)
    (H : OrderedInput.{u,v,w,i,g,r,o,a,l,b,c,d} ht C) :
    R.MarkedComparisons.{u,v,w,i,g,r,o,a,b,c,d} p := by
  refine ⟨?_,?_,H.other⟩
  · intro s
    by_cases hs : s ∈ Set.range (pad p.keep)
    · obtain ⟨t,rfl⟩ := hs
      obtain ⟨Y,A,hg,hk⟩ := H.padded t
      exact ⟨Y.large,A,Y.upper,hk,hg⟩
    exact (H.remaining s hs).1
  intro s f hf
  by_cases hs : s ∈ Set.range (pad p.keep)
  · obtain ⟨t,rfl⟩ := hs
    obtain ⟨Y,_⟩ := H.padded t
    obtain ⟨h,hm,e⟩ := Y.on_overlap ind (hy t) f hf
    refine ⟨h,hm,?_⟩
    rw [U.padded ht C ord]
    exact e.trans (B.occurrenceForm_apply p.residual t (C.residualMap f))
  exact (H.remaining s hs).2 f hf

include ord ind in
theorem route (ha : U.Assigned) (ops : R.InductionOperators x) (desc : R.Descent p)
    (A : C.PrincipalContraction D) (hy : D.ECR1 p.residual) (hz : D.ECR2 p.residual)
    (later : (∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y) →
      OrderedInput.{u,v,w,i,g,r,o,a,l,b,c,d} ht C) :
    R.TraceRoute.{u,v,w,i,g,r,o,a,b,c,d} x (R.markedValue p) := by
  apply Models.route.{u,v,w,i,g,r,o,a,b,c,d} (p := p) (R := R) (M := U.M)
    U.models U.marking ha ht ops desc
  · intro f t hm
    have e := U.principal ht C ord ind A hy f t hm
    rw [U.distribution,U.models.markedValue] at e
    exact e
  intro first
  exact U.comparisons ht C ord ind hz (later first)

end MarkedModel
end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
