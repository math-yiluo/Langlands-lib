import Langlands.Endoscopy.CoTempered.JacquetFieldSteps
import Langlands.Endoscopy.CoTempered.GoodPartKeysProof

/-! # Recovery at the split-plane endpoint -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetEndpoint
open Langlands.Endoscopy.Classification Parameter Packet PacketTable.AubertFamily
open Langlands.LocalFactor CommonClosure JacquetBlocks JacquetSegments JacquetOccurrence
open scoped Classical
universe u g r i o w t v k a l s f q j z s₁ s₂

section Empty
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} {L : TableLabels B W}
    {τ : TableOcc B} {n : ℕ}

/-- A good tempered occurrence with no labelled blocks has degree zero. -/
theorem degree_zero (empty : TableOcc.param L τ = 0) : τ.key.G.degree = 0 := by
  have : IsEmpty (B.P τ.key).I := by
    refine ⟨fun j => ?_⟩
    have h := (TableOcc.mem_param L (z := τ)).mpr ⟨j,rfl⟩
    rw [empty] at h
    exact Multiset.notMem_zero _ h
  rw [← B.degree]
  simp [ECR.Catalog.dimension,ECR.Parameter.blocks,ECR.Catalog.expand,τ.good]

private theorem noIndices (x : Key K) (zero : x.G.degree = 0) : IsEmpty (B.P x).I := by
  have h := blocks_eq_zero_of_dimension_eq_zero (B := B) _ ((B.degree x).trans zero)
  refine ⟨fun j => ?_⟩
  have mem := good_mem (B := B) x j
  rw [h] at mem
  exact Multiset.notMem_zero _ mem

/-- Use the whole group at the transposed key, without adjoining a GL
block. Both index sets are empty, so the assignment alone gives the
required row and the occurrence over the original derivative. -/
theorem wholeTarget (U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,s} B n)
    (assigned : U.Assigned) (basis : W ↪ U.R.Class) (empty : TableOcc.param L τ = 0) :
    ∃ Y : JacquetTarget.{g,r,i,o,w,t,v,k,s} (PacketTable.Presentation.whole B τ.transpose) L,
      Y.occ = τ ∧ Y.dual = U.J := by
  have zero := degree_zero empty
  have le : τ.key.G.degree ≤ n := zero.symm ▸ Nat.zero_le _
  let p := PacketTable.Presentation.whole B τ.transpose
  let P : JacquetPreimage p τ := JacquetPreimage.ofResidual τ.transpose.ψ rfl rfl
  let X := P.row U le
  have : IsEmpty (B.P p.residual).I := noIndices _ zero
  have : IsEmpty (B.P X.swap.original).I := noIndices _ (by rw [P.original]; exact zero)
  let E : JacquetPreimage.Coordinates X L basis :=
    ⟨⟨Equiv.equivOfIsEmpty _ _,fun j => isEmptyElim j,fun j => isEmptyElim j,fun j => isEmptyElim j⟩,
      ⟨fun j => isEmptyElim j,fun j => isEmptyElim j,fun j => isEmptyElim j⟩,
      fun j => isEmptyElim j,fun j => isEmptyElim j,fun j => isEmptyElim j⟩
  exact ⟨P.target U le assigned E,P.target_occ U le assigned E,rfl⟩

end Empty

variable {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    {Z : StarRowLabels c} {E : Type u} [Field E] [TopologicalSpace E]
    {X : StarTableData (L.table G.extension) E Z.M}
    {τ : TableOcc (L.table G.extension)}

local notation "B₀" => L.table G.extension

set_option maxHeartbeats 1600000 in
/-- Data on the negative string at a degree-zero target. The standard
module of the assigned member may be presented with any remainder. -/
structure Packed (M : StarMatchedRow.{u,g,r,i,o,w,t,v,k,a,l,s} c U Z X)
    (C : StarChain c.X.φ₀ c.X.p₀)
    (Y : JacquetTarget.{g,max g r,i,o,w,t,v,k,s} (PacketTable.Presentation.whole B₀ τ.transpose) M.T.L) where
  δ : Λ
  line : Z.Z.f δ = C.ρ
  run : JacquetRun M.T C.ρ
  perm : run.U = M.perm
  H : LocalGroup.{g}
  π : H.Irr.{g,max g r}
  rest : HalfMultisegment Λ
  standard : S.IsStandardModule (((B₀).packet τ.transpose).label Y.inducing) rest π
  packing : Packing.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,s₁,s₂} c C run Y π rest δ C.m 0
  same : (B₀).C.goodType ((B₀).P c.key).group (c.pres.gl c.T.j) →
    Nonempty (Comparison.{u,g,max g r,i,o,w,t,v,k,a,l,s,f,q,j,z} c C M.T M.D δ)

set_option maxHeartbeats 2200000 in
/-- Recover the required segment inclusion at the empty endpoint from
packing on the identity presentation. -/
theorem boundary (M : StarMatchedRow.{u,g,r,i,o,w,t,v,k,a,l,s} c U Z X)
    (C : StarChain c.X.φ₀ c.X.p₀) (ha : C.CaseA)
    (hit : M.T.system.ascend C.ρ C.d M.D.occ ((C.t-C.d)/2) = some τ)
    (param : TableOcc.param M.T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m)
    (one : c.X.D.b = 1) (empty : residualA c.X.φ₀ C.ρ C.d C.t C.m = 0)
    (assigned : U.Assigned) (rules : JacquetInduction.Rules.{u,g,r,i,o,w,t,v,k,a,l,s,f,q})
    (inf : JacquetGamma.Infinitesimal c.X.D.factors) (outside : ∀ σ, Outside M.T C.ρ σ)
    (realize : ∀ Y : JacquetTarget.{g,max g r,i,o,w,t,v,k,s}
      (PacketTable.Presentation.whole B₀ τ.transpose) M.T.L, Y.occ = τ → Y.dual = U.J →
      Nonempty (Packed.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,s₁,s₂} (τ := τ) M C Y)) :
    Nonempty (Boundary.{u,g,max g r,i,o,w,t,v,k,a,l,s,f,q,j,z} c C M.T M.D) := by
  have basis : W ↪ U.R.Class := by rw [← M.infinitesimal]; exact M.D.basis
  obtain ⟨Y,occ,dual⟩ := wholeTarget U assigned basis (param.trans empty)
  obtain ⟨P⟩ := realize Y occ dual
  have act : JacquetHead.Action M.D.dual P.run.U := by rw [P.perm]; exact M.action
  have act' : JacquetHead.Action Y.dual P.run.U := by rw [dual,← M.dual]; exact act
  have source := Z.ordinary P.δ
  rw [P.line] at source
  refine ⟨⟨one,empty,P.δ,JacquetBasisA.ofFamily c.blocks.weilFamily (L.presents _ _) inf source,
    ?_,P.same⟩⟩
  obtain ⟨hd,ht,_⟩ := chain C empty
  have len : (C.t-C.d)/2 = 0 := by rw [hd,ht]
  have crit := rules.criterion M.T.spectrum (fun σ b n _ _ => TableOcc.gen_sq M.T.L σ b n) M.T.top
  let pack : Packing.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,s₁,s₂} c C P.run Y P.π P.rest P.δ C.m
      ((C.t-C.d)/2) := by rw [len]; exact P.packing
  let recov := Packing.recoveryA.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,s₁,s₂}
    (D := M.D) (c := c) (C := C) (T := M.T) (Z := Y) (L := P.run) pack rules.proj crit
    act act' ha (by rw [occ]; exact hit) (outside _) (fun _ _ σ _ => outside σ)
  have pos : 0 < C.m := Multiset.count_pos.mpr (C.mem C.d le_rfl C.dt rfl)
  have parts := (recov.recover C.hd pos c.mark.hnt.standard₀ P.standard).2.1
  rw [parts]
  exact Multiset.le_add_left _ _

end Langlands.Endoscopy.CoTempered.JacquetEndpoint
