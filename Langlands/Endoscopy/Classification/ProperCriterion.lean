import Langlands.Endoscopy.Classification.ProperLevel
import Langlands.Endoscopy.Classification.ProperCharts

/-! # Separating proper packet construction from transfer in the p-adic case -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet CoTempered CoTempered.PacketCoordinates CoTempered.OrderedSwap Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4500000
universe u t v k i g r o a l f b d z s m
variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

namespace PacketTable.Transfers.Operators
variable {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}
    {Q : ECR.Spectrum.PacketAt.{t,v,k,i,g,max g (max g r+1),o} B.S (B.P x)}

/-- Test each positive presentation against the same section. -/
def SectionLevels (R : D.Operators) (p : B.Presentation x) : Prop :=
  ∀ q : B.Presentation x, 0 < q.t → ∃ C : R.ProperLevel p q, C.Tests

/-- The matching identities use only one section of one positive presentation.
The ordered datum is still indexed by the full representative. -/
structure SectionTransfer (R : D.Operators) (p : B.Presentation x) : Prop where
  principal : ∀ f h, (D.L x).matching (D.L x).principal f h →
    (D.L x).extendedTheta f = B.shiftedValues x (R.sectionValue p) 0 h.val
  ordered : ∀ s f, B.S.Support (B.P x) s f → ∀ h, (D.E x s).Matches f h →
    (D.E x s).value h = B.shiftedValues x (R.sectionValue p) s f

theorem ProperModel.levels (M : R.ProperModel.{t,v,k,i,g,r,o,a} x Q) (ht : 0 < p.t) :
    R.SectionLevels p := by
  intro q hq
  obtain ⟨C,_⟩ := ProperLevel.exists_inside R p q (B.group x).identity
  exact ⟨C,ProperModel.tests.{t,v,k,i,g,r,o,a} M ht hq C⟩

theorem ProperModel.transfer_iff (M : R.ProperModel.{t,v,k,i,g,r,o,a} x Q) (ht : 0 < p.t) :
    R.SectionTransfer p ↔ ECR.ECR1Statement Q (D.L x) ∧ ∀ s, ECR.ECR2Statement Q (D.E x s) := by
  have e := ProperModel.distribution.{t,v,k,i,g,r,o,a} M ht
  constructor
  · intro h
    exact ⟨fun f g m => (h.principal f g m).trans (e 0 g.val).symm,
      fun s f hf g m => (h.ordered s f hf g m).trans (e s f).symm⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨fun f g m => (h₁ f g m).trans (e 0 g.val),
    fun s f hf g m => (h₂ s f hf g m).trans (e s f)⟩

theorem ProperModel.change_reference (M : R.ProperModel.{t,v,k,i,g,r,o,a} x Q)
    {q : B.Presentation x} (ht : 0 < p.t) (hu : 0 < q.t) :
    R.SectionTransfer p ↔ R.SectionTransfer q :=
  (ProperModel.transfer_iff.{t,v,k,i,g,r,o,a} M ht).trans
    (ProperModel.transfer_iff.{t,v,k,i,g,r,o,a} M hu).symm

/-- For a fixed reference, separate the comparison of the sections from the
endoscopic measurements of its trace. -/
theorem properPacket_iff (ht : 0 < p.t)
    (realize : R.SectionLevels p → ∃ Q, R.ProperModel.{t,v,k,i,g,r,o,a} x Q ∧
      B.PacketValues x (B.shiftedValues x (R.sectionValue p)) Q) :
    (∃ Q, R.ProperPacket.{t,v,k,i,g,r,o,a} x (R.sectionValue p) Q) ↔
      R.SectionLevels p ∧ R.SectionTransfer p := by
  constructor
  · rintro ⟨Q,h⟩
    have M : R.ProperModel.{t,v,k,i,g,r,o,a} x Q := ⟨h.unitary,h.compare⟩
    exact ⟨ProperModel.levels.{t,v,k,i,g,r,o,a} M ht,
      (ProperModel.transfer_iff.{t,v,k,i,g,r,o,a} M ht).mpr ⟨h.ecr1,h.ecr2⟩⟩
  rintro ⟨l,t⟩
  obtain ⟨Q,M,h⟩ := realize l
  obtain ⟨h₁,h₂⟩ := (ProperModel.transfer_iff.{t,v,k,i,g,r,o,a} M ht).mp t
  exact ⟨Q,h,M.unitary,h₁,h₂,M.compare⟩

end PacketTable.Transfers.Operators

namespace LocalSystem
open PacketTable.Transfers.Operators
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{t} p}
    {L : LocalSystem.{t,v,k,i,t,max (t+1) r,o,a} (localWeilGroup F)}
    {G : Index (Quadratic (localWeilGroup F))} {ψ : G.Param} {C D : Comparisons (localWeilGroup F)}

/-- Equivalences for a chosen positive reference. The rational position may be
in any positive presentation of the key. -/
theorem proper_criterion
    (ordered : MixedLeviOrderedStatement.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (rules : MixedLeviOrdered.Lemmas.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (reflection : MixedAllReflection.AllReflectionStatement.{t,v,k,i,t,max (t+1) r,o,a,s,m})
    (P : L.PureRange C G) (below : (L.row.componentClaims D).Below G)
    (smaller : ∀ J : Index (Quadratic (localWeilGroup F)), J.Smaller G → ∀ φ, L.WordPacket J φ)
    (I : Reflections.{t,v,k,i,t,max (t+1) r,o} (L.table G.extension))
    (strings : L.row.TowerStrings.{t,v,k,i,max (t+1) r,o,a} F G.extension)
    (T : (L.row.ops G.extension).ProperCharts.{t,v,k,i,t,max (t+1) r,o,a} (fun _ q =>
      (L.row.ops G.extension).ProperChart.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z,s,m} q) (G.key ψ))
    {q : (L.table G.extension).Presentation (G.key ψ)} (hq : 0 < q.t) :
    let R := L.row.ops G.extension
    ((∃ Q, R.ProperModel.{t,v,k,i,t,max (t+1) r,o,a} (G.key ψ) Q) ↔ R.SectionLevels.{t,v,k,i,t,max (t+1) r,o,a} q) ∧
    ((∃ Q, R.ProperPacket.{t,v,k,i,t,max (t+1) r,o,a} (G.key ψ) (R.sectionValue q) Q) ↔
      R.SectionLevels.{t,v,k,i,t,max (t+1) r,o,a} q ∧ R.SectionTransfer.{t,v,k,i,t,max (t+1) r,o,a} q) := by
  let R := L.row.ops G.extension
  let B := L.table G.extension
  have hd : ∀ j, B.C.dim (B.C.dualConj j) = B.C.dim j := by
    obtain ⟨_,_,M,_⟩ := strings
    exact fun j => (M.dual G rfl j).dim
  have ops := proper_operators.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z} ordered rules P.packet (P.endpoint _) I hd
    (WordPacket.lowerOperators smaller) (fun _ _ _ _ c => ProperChart.ordered.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z,s,m} c reflection) le_rfl T
  have forms := L.row.proper_ind_unitary.{t,v,k,i,max (t+1) r,o,a} F below strings ψ
  obtain ⟨w,hw,hpos⟩ := T.position
  obtain ⟨N,M,X,geom⟩ := hpos.contracting
  have unit (z : B.Presentation (G.key ψ)) (hz : 0 < z.t) := forms (z.proper hz) _ (T.proper z hz).1
  have realize (h : R.SectionLevels.{t,v,k,i,t,max (t+1) r,o,a} q) := ProperModel.exists_of_levels.{t,v,k,i,t,max (t+1) r,o,a}
    (R := R) hq hw (fun c => finite_of_contraction.{t,v,k,i,t,max (t+1) r,o,a} (R := R) (p := w)
      geom c (unit w hw c)) (fun z hz => (ops z hz).1) (fun he z hz => (ops z hz).2 he) unit h
  refine ⟨⟨?_,?_⟩,properPacket_iff.{t,v,k,i,t,max (t+1) r,o,a} hq realize⟩
  · rintro ⟨Q,h⟩
    exact ProperModel.levels.{t,v,k,i,t,max (t+1) r,o,a} h hq
  intro h
  obtain ⟨Q,hQ,_⟩ := realize h
  exact ⟨Q,hQ⟩

end LocalSystem
end Langlands.Endoscopy.Classification
