import Langlands.Endoscopy.CoTempered.JacquetExhaustion
import Langlands.Endoscopy.CoTempered.JacquetFiber
import Langlands.Endoscopy.CoTempered.JacquetLastRow

/-! # The split endpoint of the full Jacquet step -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetEndpoint
open Langlands.Endoscopy.Classification Parameter JacquetBlocks JacquetSegments JacquetInsertion
open Langlands.MoeglinWaldspurger.Derivation Langlands.Classification.LeftCuspidalDerivative
open SmoothRep
open scoped Classical
universe u g r i o w t v k a l h f q j z
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L} {δ : Λ} {τ : TableOcc B}

/-- Same-type data with the original residual member as the tail of the
negative induction. The smaller standard module has no positive segments. -/
structure Comparison (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (T : JacquetTable B W)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) (δ : Λ) where
  run : JacquetRun T C.ρ
  action : JacquetHead.Action D.dual run.U
  large : JacquetAmbient c T D
  inputs : ∀ H : large.Laws, (large.setting H).Inputs
  small : Row c T D
  empty : S.IsStandardModule (c.X.D.residual.packet.label c.X.D.residual.occ) 0
    (c.X.D.residual.packet.label c.X.D.residual.occ)
  model : Model.{g,r,l,z,j} S c.X.D.ambient.group (c.X.D.residual.packet.label c.X.D.residual.occ)
    (c.X.D.residual.packet.label c.X.D.residual.occ)
    ((0 : HalfMultisegment Λ).hnt c.mark.ρ c.X.D.factors.a c.X.D.factors.b) δ C.d C.m 0
  product : JacquetProduct.{g,r,i,o,f,q,_,z} run.N c.ambientClass (tail c) C.d C.m 0
    c.X.D.ambient c.X.D.residual (model.Y 0)

namespace Comparison
variable (P : Comparison.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z} c C T D δ)

/-- Inserting all removed segments gives the ordered embedding at the
specified residual member. -/
theorem embedding (insert : JacquetInsertionStatement.{g,r,l,z,j})
    (hb : c.X.D.b = 1) (line : c.mark.ρ = δ → c.X.block = C.ρ)
    (away : ∀ e, (c.X.block,e) ∉ c.X.φ₀)
    (parts : c.mark.hnt.m₀ = removed δ C.d C.m 0) :
    Nonempty (JacquetEmbedding.{f,q,_} P.run.N c.ambientClass (tail c) C.d C.m 0) := by
  have hm : 0 < C.m := Multiset.count_pos.mpr (C.mem C.d le_rfl C.dt rfl)
  have diff : c.mark.ρ ≠ δ := by
    intro h
    apply away C.d
    rw [line h]
    exact C.mem C.d le_rfl C.dt rfl
  have big := c.mark.hnt.isStandardModule
  rw [parts,← zero_add (removed δ C.d C.m 0)] at big
  have small := P.empty
  have none : (0 : HalfMultisegment Λ).hnt c.mark.ρ c.X.D.factors.a c.X.D.factors.b = 0 := by
    change c.X.D.factors.b.val = 1 at hb
    simp [HalfMultisegment.hnt,HalfMultisegment.doubled,hb]
  rw [← none] at small
  obtain ⟨m,hm⟩ := insert _ _ _ 0 δ c.mark.ρ C.d C.m 0 _ _ C.hd hm diff
    (by intro x hx; exact (Multiset.notMem_zero _ hx).elim) big small P.model
  let Z := P.product
  let _ := Z.prime
  let _ := Z.ng
  refine ⟨⟨Z.p,Z.F,Z.P,Z.ρ,Z.x,Z.off,Z.offset,Z.G,Z.line,Z.n,Z.D,Z.finite,
    Z.π,Z.start,Z.last,Z.source,Z.target,Z.bound,Z.fits,Z.reads,?_⟩⟩
  exact ⟨ofHom (Z.full.toIntertwiningMap.comp ((pullbackMap Z.large m).comp Z.first.toIntertwiningMap)),
    Z.full.injective.comp (hm.comp Z.first.injective)⟩

include P in
/-- The two marks at the split endpoint and the identification of the
selected derivative, even though the endpoint has no packet presentation. -/
theorem marks (crit : T.system.Criterion) (ambient : JacquetAmbientStatement.{u,g,r,i,o,w,t,v,k,a,l,h})
    (word : JacquetWordStatement.{f,q,max (r+1) g v}) (insert : JacquetInsertionStatement.{g,r,l,z,j})
    (b : StarMember.{g,r,i,o}) (hb : c.X.D.b = 1) (line : c.mark.ρ = δ → c.X.block = C.ρ)
    (hd : C.d = 2) (ht : C.t = 2) (parts : c.mark.hnt.m₀ = removed δ C.d C.m ((C.t-C.d)/2))
    (hit : T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some τ)
    (hp : TableOcc.param T.L τ = 0) :
    ∃ (M : JacquetMark.{u,g,r,i,o,w,max o t,o} T.system c.X D.occ)
      (M' : JacquetMark.{u,g,r,i,o,w,max o t,o} T.system (endpoint c.X b hb) τ),
      ∀ σ, T.system.ascend C.ρ C.d (M.T.dual M.summand) ((C.t-C.d)/2) = some σ →
        σ = M'.T.dual M'.summand := by
  have h0 : (C.t-C.d)/2 = 0 := by omega
  rw [h0] at parts
  rw [h0,hd] at hit
  change T.system.deriv C.ρ 2 D.occ = some τ at hit
  have H := ambient P.large
  have I := P.inputs H
  have mem := C.mem C.d le_rfl C.dt rfl
  rw [hd] at mem
  let step : (P.large.setting H).LastStep C.ρ τ := ⟨crit,hb,mem,hit,hp⟩
  obtain ⟨Z⟩ := P.embedding insert hb line step.away parts
  have e := P.small.identify word P.large H P.run P.action hd hb Z (step.deriv c.y.2)
  have hmark : c.X.D.residualValue = T.system.cotValue (step.image c.y.2) c.X.block c.X.D.b := by
    have h : TableOcc.param T.L (step.image c.y.2) = 0 + Multiset.replicate 2 (c.X.block,c.X.D.b) :=
      step.param c.y.2
    rw [e] at h ⊢
    exact P.small.marked hb P.large.same h
  refine ⟨P.large.mark H I, ⟨step.fiber,step.inputs I,c.y.2,H.hnt,rfl,rfl,rfl,rfl,hmark⟩,?_⟩
  intro σ eq
  rw [h0,hd] at eq
  exact Option.some.inj (eq.symm.trans (step.deriv c.y.2))

end Comparison

/-- Input for the empty-parameter alternative. The ordinary segments are
only required to contain the string, with its full bottom multiplicity. -/
structure Boundary (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (T : JacquetTable B W)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) where
  one : c.X.D.b = 1
  empty : residualA c.X.φ₀ C.ρ C.d C.t C.m = 0
  δ : Λ
  basis : JacquetBasisA c C δ
  segments : removed δ C.d C.m ((C.t-C.d)/2) ≤ c.mark.hnt.m₀
  same : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
    Nonempty (Comparison.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z} c C T D δ)

/-- Construct the endpoint lift at the actual derivative occurrence. -/
theorem Boundary.lift (P : Boundary.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z} c C T D)
    (criterion : JacquetCriterionStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1)})
    (ambient : JacquetAmbientStatement.{u,g,r,i,o,w,t,v,k,a,l,h})
    (word : JacquetWordStatement.{f,q,max (r+1) g v}) (insert : JacquetInsertionStatement.{g,r,l,z,j})
    (direct : DirectSumLStatement.{u}) (ordinary : JacquetOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l})
    (matchWeil : InitialWeilMatchStatement.{u,w}) (sum : InitialFamilySumStatement.{u,w})
    (hit : T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some τ)
    (param : TableOcc.param T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m) :
    Nonempty (JacquetLiftA.{u,g,r,i,o,w,t,v,k,a,l,h,o} c C T D τ) := by
  have hp := param.trans P.empty
  obtain ⟨hd,ht,_⟩ := chain C P.empty
  obtain ⟨deg,parts⟩ := exhaust P.basis matchWeil P.empty P.segments
  let b := StarMember.ofKey B τ.key τ.occ
  refine ⟨⟨endpoint c.X b P.one,.inr ⟨rfl,hp,P.one,rfl,HEq.rfl⟩,rfl,rfl,rfl,rfl,HEq.rfl,?_,
    models P.basis b P.one direct ordinary matchWeil sum deg parts⟩⟩
  by_cases good : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)
  · obtain ⟨Q⟩ := P.same good
    have crit := criterion T.spectrum (fun σ b n _ _ => TableOcc.gen_sq T.L σ b n) T.top
    obtain ⟨M,M',h⟩ := Q.marks crit ambient word insert b P.one P.basis.line.labels hd ht parts hit hp
    exact .inr ⟨M,M',fun _ _ => h⟩
  · exact .inl ⟨good,c.T.oddOther (by rw [P.one]; exact odd_one) good⟩

end Langlands.Endoscopy.CoTempered.JacquetEndpoint
