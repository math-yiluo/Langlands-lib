import Langlands.Endoscopy.CoTempered.Initial.Assembly
import Langlands.Endoscopy.CoTempered.Initial.Reflected

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR
open Langlands.LocalFactor CommonClosure
open scoped Classical

universe u g r i o w t v k a l h f
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
  {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
  (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
  (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)

variable (H : InitialTableInputs.{u,g,r,i,o,w,t,v,k,a,l,h,f} c P T D)

local notation "F₀" => c.X.D.factors
local notation "G₀" => weilSubgroup c.X.D.factors.F c.X.D.factors.E
open StandardParameter InitialOrdinary Matrix
namespace InitialOrdinaryRow
set_option maxHeartbeats 600000
variable {c P T D H} (Z : InitialOrdinaryRow c P T D H)
  (ρ : ∀ b, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim b))
  (tr : ∀ j w, trace ((ρ (c.blocks.label j)).val (w,1)).val =
    trace ((c.blocks.block j).φ.val (w,1)).val)

private theorem equalTrace {n : ℕ} {a b g : ComplexGL n} (h : g * a = b * g) :
    trace a.val = trace b.val := by
  rw [← trace_units_conj g a.val, ← Units.val_mul, h, ← Units.val_mul, mul_inv_cancel_right]

include Z tr in
private theorem temperedTrace (t : (weilSubgroup c.X.D.factors.F c.X.D.factors.E) × SL₂) :
    character c.mark.ordinary.φ t = ((T.system.param (H.res (H.A (T.spectrum.code D.occ)))).map fun z => term ρ (zeroTwist z) t).sum := by
  obtain ⟨v,d⟩ := t
  obtain ⟨w,rfl⟩ := c.mark.ordinary.coord.move.surjective v
  obtain ⟨ψ,hψ,tψ⟩ := c.mark.ordinary.parameter
  obtain ⟨σ,hσ,tσ⟩ := Z.presented.1
  obtain ⟨g,hg⟩ := Quotient.exact (hψ.trans hσ.symm)
  have he : trace (ψ.val ((w,d),1)).val = trace (σ.val ((w,d),1)).val :=
    equalTrace (hg ((w,d),1))
  rw [tψ,tσ] at he
  refine he.trans ?_
  have hgood : (B.P c.mark.ordinary.key).bad = 0 := Z.row ▸ (H.res (H.A (T.spectrum.code D.occ))).good
  change _ = ((Finset.univ.val.map (T.L.label (H.res (H.A (T.spectrum.code D.occ))).key)).map _).sum
  rw [Z.row]
  simp only [ECR.Parameter.blocks, ECR.Catalog.expand, hgood, Multiset.map_zero,
    zero_add,add_zero,Multiset.map_map,Function.comp_def]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl fun i _ => ?_
  obtain ⟨j,hj,_,ht⟩ := Z.tempered i
  rw [ht, zeroTwist, hj]
  simp only [term,zpow_zero,mul_one]
  exact congrArg (· * _) (tr j (c.mark.ordinary.coord.move w)).symm

private theorem segmentTraceEq {a : ℕ} {n : ℕ+} (M : ComplexGL (a * n.val)) (A : ComplexGL a)
    (d : SL₂) (x : ℂ)
    (h : ∀ i j r s, M.val (finProdFinEquiv (i,r)) (finProdFinEquiv (j,s)) =
      x * A.val i j * GlobalGL.arthurEntry n d r s) :
    trace M.val = trace A.val * x * trace (GlobalGL.arthurHom n d).val := by
  unfold trace
  rw [← Equiv.sum_comp (finProdFinEquiv (m := a) (n := n.val)),Fintype.sum_prod_type,
    Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [diag_apply,h,mul_comm x]
  rfl

include tr in
private theorem positiveTrace (s : HalfSegment Λ) (hs : s ∈ c.mark.hnt.m₀) (t : (weilSubgroup c.X.D.factors.F c.X.D.factors.E) × SL₂) :
    character (c.mark.ordinary.segment s) t = term ρ (recordSegment Z.f s) t := by
  obtain ⟨j,hj,hw⟩ := Z.attached s hs
  obtain ⟨w,d⟩ := t
  refine (segmentTraceEq _ (c.mark.ordinary.weil s.ρ w) d _ (c.mark.ordinary.formula s hs w d)).trans ?_
  rw [hw,recordSegment,hj]
  exact congrArg₂ (· * ·) (congrArg (· * _) (tr j w).symm)
    (congrArg (fun n : ℕ+ => trace (GlobalGL.arthurHom n d).val) (PNat.coe_toPNat' s.len).symm)

include tr in
private theorem negativeTrace (s : HalfSegment Λ) (hs : s ∈ c.mark.hnt.m₀) (t : (weilSubgroup c.X.D.factors.F c.X.D.factors.E) × SL₂) :
    character (reflect c.X.D.factors.lift (c.mark.ordinary.segment s)) t = term ρ (Z.f s.ρ,-s.mid,s.len.val) t := by
  refine reflectedTerm c.X.D.factors.lift ρ _ (recordSegment Z.f s) (Z.positiveTrace ρ tr s hs) ?_ t
  intro w
  obtain ⟨j,hj,_⟩ := Z.attached s hs
  have ht (v) : trace ((ρ (recordSegment Z.f s).1).val (v,1)).val =
      trace ((c.blocks.block j).φ.val (v,1)).val :=
    (congrArg (fun b => trace ((ρ b).val (v,1)).val) hj).trans (tr j v)
  rw [ht,ht]
  refine blockDual c.X.D.factors.lift _ (c.blocks.trivialDeligne j) ?_ w
  have h := c.blocks.dual j
  cases hl : c.X.D.factors.lift <;> rw [hl] at h <;> exact h

include Z in
private theorem positive : ∀ z ∈ standardTwists (T.system.param (H.res (H.A (T.spectrum.code D.occ)))) (H.seg (H.A (T.spectrum.code D.occ))), 0 < z.2.2 := by
  intro z hz
  rw [standardTwists,Z.inducing,Multiset.mem_add] at hz
  rcases hz with hz | hz
  · change z ∈ (Finset.univ.val.map (T.L.label (H.res (H.A (T.spectrum.code D.occ))).key)).map zeroTwist at hz
    rw [Z.row,Multiset.map_map, Multiset.mem_map] at hz
    obtain ⟨i,_,rfl⟩ := hz
    exact (Z.tempered i).choose_spec.2.1
  rw [Multiset.mem_add,Multiset.map_map] at hz
  rcases hz with hz | hz <;> obtain ⟨s,_,rfl⟩ := Multiset.mem_map.mp hz <;> exact s.len.pos

include Z tr in
theorem shape (hd : DirectSumLStatement.{u}) (ht : ∀ b (d : SL₂), (ρ b).val (1,d) = 1) :
    InitialFamilyShape c.X.D.factors.F c.X.D.factors.E c.X.D.factors.φπ₀ ρ
      (standardTwists (T.system.param (H.res (H.A (T.spectrum.code D.occ)))) (H.seg (H.A (T.spectrum.code D.occ)))) := by
  apply shapeOfTrace ρ ht hd _ _ Z.positive
  intro t
  rw [c.mark.ordinary.decomposes.character_eq, standardTwists, Z.inducing, paired]
  simp only [Multiset.map_cons,Multiset.map_add, Multiset.map_map,Function.comp_def,
    Multiset.sum_cons,Multiset.sum_add]
  rw [Z.temperedTrace ρ tr]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) ?_ ?_)
  · exact congrArg Multiset.sum (Multiset.map_congr rfl fun s hs => Z.positiveTrace ρ tr s hs t)
  · exact congrArg Multiset.sum (Multiset.map_congr rfl fun s hs => Z.negativeTrace ρ tr s hs t)

end InitialOrdinaryRow

theorem initialOrdinaryCheck (hA : ArthurBlocksStatement.{u})
    (hsh : StarShapeStatement.{u,g,r,i,o,w,t,v,k}) (hd : DirectSumLStatement.{u})
    (hpresent : B.Presents c.pres.residual) (hp : T.Previous)
    (Z : InitialOrdinaryRow c P T D H)
    (hT : TensorBlocksStatement.{u}) (hB : BlockGammaStatement.{u,u})
    (hs : WeilSpectrumStatement.{u,u}) (hL : BlockLambdaStatement.{u})
    (h : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      Nonempty (InitialSameTable c P T D H)) :
    c.X.Almost P → c.X.D.Equation := by
  exact initialAssemblyCheck c P T D H hA hsh hd hpresent hp
    (fun ρ ht tr => Z.shape ρ tr hd ht) hT hB hs hL h

end Langlands.Endoscopy.CoTempered
