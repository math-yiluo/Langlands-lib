import Langlands.Endoscopy.Classification.LocalPrincipalGeometricInduction
import Langlands.Endoscopy.Classification.LocalPrincipalRoots
import Langlands.Endoscopy.Classification.LocalPrincipalDescentProof
import Langlands.Endoscopy.Classification.LocalPrincipalTraceProof
import Langlands.Endoscopy.Classification.LocalPrincipalInductionProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactorProof

noncomputable section
namespace Langlands.Endoscopy.Classification
open SimultaneousTransfer TwistedAubert
open scoped Classical
universe u v w i g r o a b d

namespace PrincipalCuts
variable {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
  {θ : MulAut G.X} {τ : MulAut M.X}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {R : Row M N τ} {S : Row G H θ}

/-- One common normalization fixes the absolute factor on the whole graph of `e`. -/
theorem Row.Factors.eq (hb : Bifactor.LeviBifactorStatement.{u,b,g}) {e : R.source ≃ S.source}
    (h : R.Factors F S e) (x : R.source) : R.factor x.val = S.factor (e x).val := by
  obtain ⟨b,B,hb₁,hB,hr,hp,hx⟩ := h
  obtain ⟨z,hz⟩ := hx ⟨x.val,x.property⟩
  have hc := hb b B (fun i j => e i = j)
    (by rintro i _ rfl; exact hr i)
    (by rintro i _ rfl k _ rfl; exact hp i k)
  have he := hc.2 _ _ 1 hb₁ hB ⟨z,e z,rfl,by rw [one_mul]; exact hz⟩ x (e x) rfl
  simpa only [one_mul] using he

/-- Both lifted weights agree with those of the same ambient row. -/
theorem Row.Restricts.lifts (hb : Bifactor.LeviBifactorStatement.{u,b,g})
    {P : Descent G θ M τ} {Q : Descent H 1 N 1} {rows : Set (Row G H θ)}
    (h : R.Restricts F P Q S) (hs : S ∈ rows) : R.Lifts P Q rows := by
  obtain ⟨e,f,he,hf,hb'⟩ := h
  refine ⟨fun x => (e x).val, fun y => (f y).val, he, hf, ?_⟩
  apply Submodule.subset_span
  refine ⟨S,hs,?_⟩
  unfold weights liftWeights
  rw [← Finset.sum_coe_sort S.source, ← Finset.sum_coe_sort S.target,
    ← Equiv.sum_comp e, ← Equiv.sum_comp f]
  exact Prod.ext (Finset.sum_congr rfl fun x _ => by rw [hb'.eq hb x]) rfl

end PrincipalCuts

namespace PacketTable.GLComparison
open PrincipalCuts

theorem PrincipalData.FactorDescent.rowDescent
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (hb : Bifactor.LeviBifactorStatement.{b,b,g}) {A : Y.PrincipalData}
    (h : A.FactorDescent) : A.RowDescent := by
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  intro s hs t ht R hR
  obtain ⟨S,hS,hc⟩ := h s hs t ht R hR
  exact hc.lifts hb hS

theorem principalGeometricInduction_of_inputs
    (hb : Bifactor.LeviBifactorStatement.{b,b,g})
    (hd : PrincipalDescentStatement.{u,v,w,i,g,r,o,a,b,d})
    (ht : PrincipalTraceStatement.{u,v,w,i,g,r,o,a,b,d})
    (hi : InductionStatement.{u,v,w,i,g,r,o,a,b,d}) :
    PrincipalGeometricInductionStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro W _ _ K B D x z p _ E H Y A _ h hu hp hf
  obtain ⟨ho,hc⟩ := ht A (A.traceCharts h hu)
  exact hi Y A hp (hd A (hf.rowDescent hb)) ho hc

/-- Geometric restriction of the measured rows gives compatibility with normalized
induction at every stable cut. -/
theorem principalGeometricInduction :
    PrincipalGeometricInductionStatement.{u,v,w,i,g,r,o,a,b,d} :=
  principalGeometricInduction_of_inputs Bifactor.leviBifactor principalDescent
    principalTrace principalInduction

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
