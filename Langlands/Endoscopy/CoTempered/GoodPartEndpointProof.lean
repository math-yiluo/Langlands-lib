import Langlands.Endoscopy.CoTempered.GoodPartEndpoint
import Langlands.Endoscopy.CoTempered.GoodPartSourceProof
import Langlands.Endoscopy.CoTempered.GoodPartStandardProof
import Langlands.Endoscopy.CoTempered.GoodPartValuesProof
import Langlands.Endoscopy.CoTempered.EmptyGoodParameterProof
import Langlands.Endoscopy.CoTempered.SegmentFormulaProof

/-! # Computing the original equation through the smaller tempered packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne StandardParameter StandardModules
open Langlands.VirtualRepresentation.Weil Filter _root_.Topology
open scoped Classical

universe u g r i o t v k a l e

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}} {T : StarKeyData D B p}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {N : p.Counts} {j : N.Occ}

/-- Read the HNT standard module on the two actual packet labels. -/
theorem StarMarked.standardAt (Q : StarMarked R S T N j) :
    S.IsStandardModule ((B.packet x).label T.ambientOcc)
      (Q.hnt.m₀.hnt Q.ρ D.factors.a D.factors.b) ((B.packet T.τ).label T.residualOcc) := by
  have h := Q.hnt.isStandardModule
  rw [T.ambient,T.residual] at h
  exact h

theorem StarMarked.ordinaryAt (Q : StarMarked R S T N j) :
    BlockParameters.AtKey Q.ordinary.key Q.ordinary.coord.move Q.ordinary.φ := by
  obtain ⟨ψ,hψ,hφ⟩ := Q.ordinary.parameter
  exact ⟨ψ,hψ,fun w z => hφ w z ((artinNorm D.factors.F D.factors.E).diagonal
    (Q.ordinary.coord.move w))⟩

theorem StarMarked.ordinaryStandard (Q : StarMarked R S T N j)
    (A : SegmentParameters S D.factors.lift) (hA : A.rep = Q.ordinary.segment) :
    A.Standard D.factors.φπ₀ Q.hnt.m₀ Q.ordinary.φ := by
  unfold SegmentParameters.Standard SegmentParameters.piece
  rw [hA]
  exact Q.ordinary.decomposes

set_option maxHeartbeats 1600000 in
theorem goodPartEndpoint : GoodPartEndpointStatement.{u,g,r,i,o,t,v,k,a,l,e} := by
  intro V _ _ K B x y p D T J R Λ S N j Q P cat h hb hdim E hs
  obtain ⟨⟨k,hk,_⟩,hp⟩ := (goodPartSource h E.ambient).2 T.ambientOcc
  have mult (c : (B.packet y).Occ) := goodPartStandard P.G E.vertical _ _ (E.split c)
  obtain ⟨σ,hσ⟩ := (mult k).2.1
  have std := ((mult k).2.2 E.γ _ _ _ E.head (E.empty k) hk σ hσ).2
  obtain ⟨hm,he⟩ := E.unique _ _ _ _ _ Q.standardAt std
  have hshift : Q.hnt.m₀ = S.positive P.d := by
    change D.factors.b.val = 1 at hb
    simpa [HalfMultisegment.hnt, HalfMultisegment.doubled, hb] using hm
  subst σ
  have free : (B.packet T.τ).MultiplicityFree := fun _ _ e => E.temp.2.1.injective (Subtype.ext e)
  have nat (i : (B.packet y).Occ) (r : (B.packet T.τ).Occ) := (mult i).1 ((B.packet T.τ).label r)
  have res := ((branching_source E.branch free nat T.residualOcc).2 k hσ).2
  have pair : SamePairing B x T.τ T.ambientOcc T.residualOcc := by
    obtain ⟨f,hf⟩ := h.reindex
    intro i r hir
    obtain ⟨i,rfl⟩ := f.surjective i
    have er := res ((B.P y).family.gen i)
    rw [E.gen r i (hir.symm.trans (hf i))] at er
    exact (hp k hk (f i) i (hf i)).trans er.symm
  obtain ⟨A,hA,ht⟩ := segmentFormula S D.factors.lift Q.ordinary.weil Q.ordinary.segment P.segments
  have hstd := Q.ordinaryStandard A hA
  rw [hshift] at hstd
  obtain ⟨_,hclass,hg⟩ := emptyGoodParameter T P.blocks P.presents P.compatible hdim A P.L P.G
    0 Q.ordinary.key Q.ordinary.coord.move Q.ordinary.φ P.idx P.removed ht (P.strings A hA)
    P.ordinary P.compatible' Q.ordinaryAt E.includes (by rw [hA]; exact P.central)
    (by rwa [zero_add]) hs
  exact ⟨hshift,pair,hclass,hg,((goodPartValues.1 B cat T).2 hb pair).2 hg⟩

end Langlands.Endoscopy.CoTempered
