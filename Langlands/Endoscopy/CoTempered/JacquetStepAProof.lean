import Langlands.Endoscopy.CoTempered.JacquetSignProof
import Langlands.Endoscopy.CoTempered.JacquetGammaProof

/-! # The scalar implication of the first Jacquet step -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Filter _root_.Topology
universe u g r i o w v j

private theorem residual_value {A B : StarMember.{g,r,i,o}} {x : Option A.J} {y : Option B.J}
    (h : A = B) (he : HEq x y) : A.value x = B.value y := by
  subst B
  rw [eq_of_heq he]

private theorem transfer_equation {X Y : StarData.{u,g,r,i,o}} {f : ℂ → ℂ} {a : ℂ}
    (hb : Y.b = X.b) (ht : Y.residualValue = X.residualValue)
    (ha : X.ambientValue = a * Y.ambientValue)
    (hf : Langlands.Endoscopy.LocalFactor.ExtendsAtZero f a)
    (hr : X.factors.ratio =ᶠ[𝓝[≠] 0] fun s => f s * Y.factors.ratio s)
    (hy : Y.Equation) : X.Equation := by
  obtain ⟨g,hg,hg0,eg⟩ := hf
  obtain ⟨k,hk,hk0,ek⟩ := hy
  refine ⟨fun s => g s * k s, hg.mul hk,?_,hr.trans (eg.mul ek)⟩
  simp only [hg0,hk0,ha,hb,ht]
  split
  · rfl
  · exact (mul_div_assoc _ _ _).symm

theorem jacquetStepA : JacquetStepAStatement.{u,g,r,i,o,w,v,j} := by
  intro ha hi hr hz W _ X Y C hc H
  obtain ⟨ht,hp,hv,hlt⟩ := H.runData ha hc
  have hs := H.sign ha hc hp hv
  have he := H.factors.ratio hr hz hi
  refine ⟨ht,hp,hv,hlt,hs,he,?_⟩
  have h := hz hi H.factors.q H.factors.Z X.block C.ρ X.D.b C.d C.t
    H.factors.hq H.factors.unitary H.factors.inverse H.factors.trivial X.D.factors.b.property
    C.hd C.dt C.parity.symm
  obtain ⟨f,hf,hf0,ef⟩ := h.2
  exact transfer_equation H.length (residual_value H.residual H.generator) hs
    ⟨f,hf,hf0,h.1.trans ef⟩ he

end Langlands.Endoscopy.CoTempered
