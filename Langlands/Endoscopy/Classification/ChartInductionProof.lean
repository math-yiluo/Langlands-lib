import Langlands.Endoscopy.Classification.ChartInduction
import Langlands.Endoscopy.Classification.ResidualFormsProof
import Langlands.Endoscopy.Classification.PacketDeterminationProof
import Langlands.Endoscopy.Classification.TensorRangeProof
import Langlands.Endoscopy.Classification.SwapCatalog
import Langlands.LocalFactor.ConductorExponentStatement
import Langlands.Topology.LocallyProfiniteProof

/-! # Deriving the residual hypothesis from one-pair charts -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure ConductorExponent
open CoTempered SimultaneousTransfer
universe u v w i h o a l
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
set_option maxHeartbeats 1400000

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F))

theorem InductionCatalog.consequences {K : Option (Quadratic (localWeilGroup F))}
    (s : L.InductionCatalog F K) : L.TowerStrings F K ∧ StandardRange (L.table K) ∧
      ∀ y, (L.table K).PairRemoval y := by
  obtain ⟨⟨A⟩,hd,E,ρ,M,e,c,hc,he,hc'⟩ := s
  refine ⟨⟨E,ρ,M,e,c,he,hc'⟩,tensorRange M A ?_ hd (L.presents K)⟩
  apply PacketTable.semisimpleParameters_of_weil E (base E)
  intro G hG
  let b : localWeilGroup E ≃* ↥(weilSubgroup E (base E)) :=
    { toFun := baseInclusion E
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨(M.weil G hG).trans b, (hc G hG).comp continuous_subtype_val⟩

end LocalSystem

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,u,max u h,o} K} {D : B.Transfers.{u,v,w,i,u,max u h,o,a}}
    {R : D.Operators} {x : Key K}

private theorem nonarch (H : LocalGroup.{u}) : NonarchimedeanGroup H.X where
  is_nonarchimedean U hu := by
    obtain ⟨V,_,hv⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig H.X).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hu
    exact ⟨V,hv⟩

theorem OnePairCharts.formulas (s : R.OnePairCharts.{u,v,w,i,h,o,a,l} x)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{u,max u h}) (hr : B.PairRemoval x) :
    R.ResidualInductionFormula.{u,v,w,i,h,o,a,l} x ∧
      ∀ q : B.Presentation x, q.t = 1 → (R.model q).Normalized (B.group x) := by
  let := nonarch (B.group x)
  let := s.second
  constructor
  · intro q ht hd
    obtain ⟨ha,hh,hs,hg,hc⟩ := s.unmarked q ht hd
    obtain ⟨C⟩ := hc
    exact C.formula packetDetermination s.endpoint hr.dualDim ord s.unimodular ha hh
  · intro q ht
    obtain ⟨ha,hh,hc⟩ := s.marked q ht
    obtain ⟨dy,⟨C⟩⟩ := hc
    exact R.normalized_of_coordinates q C s.unimodular ha hh

end PacketTable.Transfers.Operators

theorem chartInduction : ChartInductionStatement.{u,v,w,i,h,o,a,l} := by
  intro p _ F W L C G s B R A
  obtain ⟨hs,hr,hp⟩ := s.consequences F L
  refine ⟨hs,hr,hp,?_⟩
  intro ord below ψ x charts
  obtain ⟨hf,hn⟩ := charts.formulas ord (hp x)
  exact ⟨hf,hn,((residualForms F L C G below hs ψ).2 hf).2 (hp x) hn⟩

end Langlands.Endoscopy.Classification
