import Langlands.Endoscopy.Classification.ResidualMatrix
import Langlands.Endoscopy.ECR.ParabolicDescentProof
import Langlands.HarmonicAnalysis.Distribution.TensorProduct

/-! # Descent of full tests by an inducing character -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis SimultaneousTransfer ECR.Parabolic Packet Packet.BlockProjection
open scoped Classical
universe u v w i g r o a l

namespace ParabolicModel.Coordinates
variable {L H : LocalGroup.{g}} {X : Type g} [Group X] [TopologicalSpace X]
    [MeasurableSpace X] [T2Space X] [NonarchimedeanGroup L.X] [SecondCountableTopology L.X]
    {P : ParabolicModel L.X (X × H.X)} {dy : Measure (X × H.X)} (C : P.Coordinates dy)

/-- Take the ordinary normalized constant term and apply the distribution on the
first Levi factor. This gives a test on the second factor. -/
def descend (θ : Distribution X) : SchwartzBruhat L.X →ₗ[ℂ] SchwartzBruhat H.X :=
  (Distribution.partialApplyFst θ).comp
    ((Hecke.TestFunction.pullback C.e.symm.toHomeomorph).toLinearMap.comp
      (C.chart.constantTest 1 continuous_const))

theorem descend_apply (θ : Distribution X) (f : SchwartzBruhat L.X) (z : H.X) :
    C.descend θ f z = θ (C.glSlice f z) := rfl

theorem descend_zero (hc : C.Components) (θ : Distribution X) (f : SchwartzBruhat L.X)
    (z : H.X) (hz : ∀ a, (a ∈ L.identity ↔ z ∈ H.identity) → f a = 0) :
    C.descend θ f z = 0 := by
  have h : C.glSlice f z = 0 := by
    ext x
    exact Components.zero C hc f (x,z) hz
  rw [C.descend_apply, h, map_zero]

end ParabolicModel.Coordinates

namespace PacketTable.ProperInduction.MatrixChart
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [SecondCountableTopology (B.group p.residual).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    (C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P)

/-- The geometric residual test, independent of any trace identity. -/
abbrev residualMap := C.coords.descend C.theta

omit [SecondCountableTopology (B.group p.residual).X] in
theorem residual_onComponent {d : ZMod 2} {f : B.S.Test (B.P x).group}
    (hf : B.S.OnComponent d f) :
    B.S.OnComponent (G := (B.P p.residual).group) d (C.residualMap f) := by
  intro z hz
  apply C.coords.descend_zero C.components
  intro y hy
  apply hf
  change (if y ∈ (B.group x).identity then (0 : ZMod 2) else 1) ≠ d
  rw [hy]
  exact hz

omit [SecondCountableTopology (B.group p.residual).X] in
theorem residual_support {s : A (B.P p.residual).I} {f : B.S.Test (B.P x).group}
    (hf : B.S.Support (B.P x) (pad p.keep s) f) :
    B.S.Support (B.P p.residual) s (C.residualMap f) := by
  intro he
  have hg := hf (p.residual_kind.symm.trans he)
  have hx : pad p.keep s ∈ (B.P x).family.plus ↔ s ∈ (B.P p.residual).family.plus := by
    simp only [GoodFamily.plus, LinearMap.mem_ker]
    rw [BlockInclusion.det_pad (F := (B.P x).family) (G := (B.P p.residual).family)
      (f := p.keep) (fun j => congrArg B.C.dim (p.keeps j))]
  constructor
  · intro h z hz
    exact C.coords.descend_zero C.components _ f z fun y hy => hg.1 (hx.mpr h) y (mt hy.mp hz)
  · intro h z hz
    exact C.coords.descend_zero C.components _ f z fun y hy => hg.2 (mt hx.mp h) y (hy.mpr hz)

theorem residual_contract (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (f : B.S.Test (B.P x).group) : (C.residualMap f).val = (C.induction ord).contract f :=
  funext fun z => (C.contract ord f z).symm

theorem residual_trace (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (π : B.S.Irr (B.P p.residual).group) (f : B.S.Test (B.P x).group) :
    B.S.realize (B.P x).group (C.matrix π) f =
      B.S.theta (B.P p.residual).group π (C.residualMap f) := by
  rw [(C.induction ord).trace_contract (f₀ := C.residualMap f) (C.residual_contract ord f) π,
    p.residual_kind]
  simp [sheets]

/-- The matching problem phrased entirely with the geometric residual test.
The endoscopic factors belong to the two choices before and after padding. -/
def LinkedTests (D : B.Transfers.{u,v,w,i,g,max g r,o,a}) : Prop :=
  ∀ s, let small := D.E p.residual s
       let large := D.E x (pad p.keep s)
       ∃ F : Factors.{u,v,w,i,g,max (g+1) (r+1),o,a,g,l} C.data small large,
       ∀ f, B.S.Support (B.P x) (pad p.keep s) f →
         ∃ (n : ℕ) (h : Fin n → large.Tests) (k : Fin n → small.Tests),
           MatchesSum large f h ∧ MatchesSum small (C.residualMap f) k ∧
           (∀ j, F.Linked (h j) (k j)) ∧
           (n ≠ 1 → TensorRelation (B.packet x) large n ∧
             TensorRelation (B.packet p.residual) small n)

theorem transfer_iff (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (D : B.Transfers.{u,v,w,i,g,max g r,o,a}) :
    p.TransferTests D (C.induction ord) ↔ C.LinkedTests D := by
  constructor
  · intro h s
    obtain ⟨F,hF⟩ := h s
    refine ⟨F,fun f hf => ?_⟩
    obtain ⟨n,t,k,f₀,hm,hc,hk,hl,hr⟩ := hF f hf
    have e : f₀ = C.residualMap f := Subtype.ext (hc.trans (C.residual_contract ord f).symm)
    exact ⟨n,t,k,hm,e ▸ hk,hl,hr⟩
  · intro h s
    obtain ⟨F,hF⟩ := h s
    refine ⟨F,fun f hf => ?_⟩
    obtain ⟨n,t,k,hm,hk,hl,hr⟩ := hF f hf
    exact ⟨n,t,k,C.residualMap f,hm,C.residual_contract ord f,hk,hl,hr⟩

end PacketTable.ProperInduction.MatrixChart
end Langlands.Endoscopy.Classification
