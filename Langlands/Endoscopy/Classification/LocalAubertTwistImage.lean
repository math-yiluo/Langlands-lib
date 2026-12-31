import Langlands.Endoscopy.Classification.LocalAubertTwistRows
import Langlands.Endoscopy.Classification.LocalReferenceCharts

/-! Use simultaneous transfer on the two sides of a change of twist. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet PrincipalCuts SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
universe u v w i g r o a l t b d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {s : A (B.P x).I}
    {D T : B.Transfers.{u,v,w,i,g,r,o,a}} {M : Multiset B.C.Block}

namespace Side.TwistRows
variable {p q : B.Side x M} (Y : p.TwistRows.{u,v,w,i,g,r,o,a,l} q D)
    {I : Type g} {row : I → (B.group q.key).ConjugacyRow}
    (Z : q.PrincipalChart.{u,v,w,i,g,r,o,a,b,b,d} D row)

/-- Read the stable principal orbital sums on the same quotient as the
ordered orbital sums. The two lists of rows may have different indices. -/
structure StableValues where
  read : Y.source → Z.A.stable.Q →ₗ[ℂ] ℂ
  eval : ∀ R t, (Y.partner R).val.stableForm
    (restrict (B.group q.key) (q.atKey rfl (Z.target t)).val) = read R (Z.A.stable.classOf t)

variable {Y Z} (V : Y.StableValues Z)

def StableValues.Compatible (h : B.S.ConnectedTest p.factor.param.group) (y : Z.A.stable.Q) : Prop :=
  ∀ R : Y.source, R.val.stableForm (restrict (B.group p.key) (p.atKey rfl h).val) =
    (Y.ratio R : ℂ) * V.read R y

/-- Choose one representative of the stable class for all the principal
and ordered rows and obtain its GL preimage. -/
theorem StableValues.lift (proj : Z.A.LocalProjection)
    {h : B.S.ConnectedTest p.factor.param.group} {y : Z.A.stable.Q}
    (hy : Z.A.Conditions y) (hv : V.Compatible h y) :
    ∃ k, q.PrincipalImage D k ∧ Y.Stable h k ∧
      ∀ δ, (B.group q.key).orbital (row δ) (q.atKey rfl k).val = Z.read δ y := by
  obtain ⟨f,hf⟩ := Z.A.backward ((proj y).mpr hy)
  obtain ⟨t,rfl⟩ := Z.A.stable.kernel.mkQ_surjective y
  refine ⟨Z.target t, ⟨Z.source f,(Z.realizes f t).mpr hf⟩,?_,fun δ => Z.orbital δ t⟩
  intro R
  rw [V.eval R t]
  exact hv R

end Side.TwistRows

namespace Orbital.Atlas
variable {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k]
    (A : Atlas k T) {q : B.Choice T.transfer x s} (C : Charts k T q)

/-- A simultaneous comparison in stable quotients. No original matching
pair, principal preimage or equality of extended GL traces is supplied. -/
structure TwistImage where
  original : Charts k T (T.choice x s)
  installed : original.atlas = A
  rows : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,b,d} A.table x s
  pos : q.pos.TwistRows.{u,v,w,i,g,r,o,a,l} (T.choice x s).pos A.table
  neg : q.neg.TwistRows.{u,v,w,i,g,r,o,a,l} (T.choice x s).neg A.table
  posValues : pos.StableValues rows.pos
  negValues : neg.StableValues rows.neg
  posProjection : rows.pos.A.LocalProjection
  negProjection : rows.neg.A.LocalProjection
  compare : ∀ f, B.S.Support (B.P x) s f → ∀ h, C.ordMatch f h →
    ∃ (p : rows.pos.A.stable.Q) (n : rows.neg.A.stable.Q),
      rows.pos.A.Conditions p ∧ rows.neg.A.Conditions n ∧
      posValues.Compatible h.1 p ∧ negValues.Compatible h.2 n ∧
      ∀ δ, rows.rows f δ = rows.pos.read δ p * rows.neg.read δ n

variable {A C} (Y : A.TwistImage.{u,v,w,i,g,r,o,a,l,t,b,d} C)

private theorem original_match (J : Charts k T (T.choice x s)) (he : J.atlas = A)
    (f : B.S.Test (B.P x).group) (p : (B.endoscopic (T.choice x s)).Tests)
    (hm : (A.table.E x s).Matches f p) : J.ordMatch f p := by
  subst A
  exact (J.ord_iff f p).mp hm

def TwistImage.comparison : A.TwistComparison.{u,v,w,i,g,r,o,a,l,t} C where
  original := Y.original
  installed := Y.installed
  pos := Y.pos
  neg := Y.neg
  compare := by
    intro f hf h hm
    obtain ⟨p,n,hp,hn,sp,sn,val⟩ := Y.compare f hf h hm
    obtain ⟨a,ha,sa,ra⟩ := Y.posValues.lift Y.posProjection hp sp
    obtain ⟨b,hb,sb,rb⟩ := Y.negValues.lift Y.negProjection hn sn
    refine ⟨⟨a,b⟩,?_,ha,hb,sa,sb⟩
    apply original_match Y.original Y.installed
    apply (Y.rows.realizes f hf _).mpr
    intro δ
    unfold LocalGroup.OrderedOrbits.target Transfers.OrderedCuts.pair
    rw [Distribution.tensor_apply_tensor]
    exact (val δ).trans (congrArg₂ (· * ·) (ra δ).symm (rb δ).symm)

include Y in
theorem TwistImage.linked : A.Linked C := Y.comparison.linked

end Orbital.Atlas
end Langlands.Endoscopy.Classification.PacketTable
