import Langlands.Endoscopy.CoTempered.RetainedSwap
import Langlands.Endoscopy.CoTempered.JacquetPreimage
import Langlands.Endoscopy.CoTempered.JacquetRankModel
import Langlands.Endoscopy.CoTempered.StarInitialRows

/-! # Recovering the lower rank before choosing a one-block presentation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetRetained
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet JacquetBlocks
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u g r i o w t v k
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {W : Type w} {X : StarCaseData.{u,g,r,i,o,w} W} {T : StarKeyData X.D B p}
    {L : TableLabels B W} {τ : TableOcc B} {e : StarCoordinates X.D.factors τ.key.G T.base}
    (R : StarCaseRealization X T) (A : TemperedBlockLabels L R.basis τ.key e)

private theorem baseDegree (j : (B.P τ.key).I) :
    (R.basis (L.label τ.key j).1).1.val = A.dim j := by
  have h := A.label j
  unfold matrixConstituents at h
  split at h
  next hc =>
    have h' := weilConstituents_irreducible ⟨matrixObject (A.base j),hc⟩ (A.simple j)
    rw [h', Multiset.singleton_inj] at h
    rw [← h]
    change Module.finrank ℂ (Fin (A.dim j) → ℂ) = A.dim j
    simp
  next => simp at h

include A in
private theorem blockDegree (keep : Retains X.φ₀ (TableOcc.param L τ)) (j : (B.P τ.key).I) :
    X.dim (L.label τ.key j).1 * (L.label τ.key j).2 = B.C.dim ((B.P τ.key).block j) := by
  obtain ⟨m,hm,_⟩ := keep _ _ (show ((L.label τ.key j).1,(L.label τ.key j).2) ∈
    TableOcc.param L τ from (TableOcc.mem_param L).mpr ⟨j,rfl⟩)
  rw [R.blocks, ofFamily] at hm
  obtain ⟨k,_,hk⟩ := Multiset.mem_map.mp hm
  have eq : R.label k = (L.label τ.key j).1 := (Prod.mk.inj hk).1
  have hd : X.dim (L.label τ.key j).1 = A.dim j := by
    rw [← baseDegree R A j, ← eq, R.dim, R.weil]
    change _ = Module.finrank ℂ (Fin (B.C.lDim ((B.P p.residual).block k)) → ℂ)
    simp
  have h := A.trace_eq j 1 1 1
  simp only [← Prod.one_eq_mk, map_one, Units.val_one, Matrix.trace_one, Fintype.card_fin,
    PNat.toPNat'_coe (A.pos j)] at h
  rw [hd]
  exact_mod_cast h.symm

include A in
/-- Read the actual degree from the labels of the derivative. A new length
may occur, but its Weil label must come from the original parameter. -/
theorem degree (keep : Retains X.φ₀ (TableOcc.param L τ)) :
    dim X.dim (TableOcc.param L τ) = τ.key.G.degree := by
  refine Eq.trans ?_ (B.degree τ.key)
  simp only [dim, TableOcc.param, ECR.Catalog.dimension, ECR.Parameter.blocks, ECR.Catalog.expand,
    τ.good, Multiset.map_zero, zero_add, add_zero, Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  exact fun j _ => blockDegree R A keep j

variable [DecidableEq W] (C : StarChain X.φ₀ X.p₀)

/-- The rank change at the tempered occurrence, before restoring the GL factor. -/
structure Drop (p : B.Presentation x) (τ : TableOcc B) : Prop where
  change : RankChange p.residual.G τ.key.G
  strict : τ.key.G.degree < p.residual.G.degree

include A in
/-- The full ascent removes `m` copies at the first length. -/
theorem dropA (same : p.residual.G.SameFamily τ.key.G)
    (param : TableOcc.param L τ = residualA X.φ₀ C.ρ C.d C.t C.m) : Drop p τ := by
  have low := degree R A (param.symm ▸ retainsA C)
  rw [param] at low
  have hi : dim X.dim X.φ₀ = p.residual.G.degree := X.degree.trans T.degree₀.symm
  have hp : 0 < C.m := Multiset.count_pos.mpr (C.mem C.d le_rfl C.dt rfl)
  have hw : 0 < X.dim C.ρ := R.dim_pos (C.mem C.d le_rfl C.dt rfl)
  have eq := dim_residualA X.dim (φ := X.φ₀) (ρ := C.ρ) (d := C.d) (t := C.t)
    (m := C.m) rfl hp C.hd (C.mem C.t C.dt le_rfl C.parity) C.dt C.parity.symm
  rw [hi,low,mul_assoc] at eq
  exact ⟨⟨same,_,eq⟩,eq.symm ▸ Nat.lt_add_of_pos_right (by positivity)⟩

include A in
/-- The predecessor derivative removes `m-1` copies. -/
theorem dropB (same : p.residual.G.SameFamily τ.key.G) (hb : C.CaseB)
    (param : TableOcc.param L τ = residualB X.φ₀ C.ρ C.d C.m) : Drop p τ := by
  have low := degree R A (param.symm ▸ retainsB C hb)
  rw [param] at low
  have hi : dim X.dim X.φ₀ = p.residual.G.degree := X.degree.trans T.degree₀.symm
  have hp : 0 < C.m - 1 := Nat.sub_pos_of_lt hb.2.2.1
  have hw : 0 < X.dim C.ρ := R.dim_pos (C.mem C.d le_rfl C.dt rfl)
  have eq := dim_residualB X.dim (φ := X.φ₀) (ρ := C.ρ) (d := C.d) (m := C.m) rfl C.hd
  rw [hi,low,mul_assoc] at eq
  exact ⟨⟨same,_,eq⟩,eq.symm ▸ Nat.lt_add_of_pos_right (by positivity)⟩

/-- The one-block presentation over the transposed derivative, with an
ambient rank change and an actual preimage of the tempered occurrence. -/
structure Smaller {D : StarData.{u,g,r,i,o}} (T : StarKeyData D B p) (τ : TableOcc B) where
  y : Key K
  q : B.Presentation y
  residual : q.residual = τ.transpose
  change : RankChange x.G y.G
  one : q.t = 1
  block : ∀ j, q.gl j = p.gl T.j
  strict : q.residual.G.degree < p.residual.G.degree

namespace Smaller
variable {D : StarData.{u,g,r,i,o}} {T₀ : StarKeyData D B p} (S : Smaller T₀ τ)

/-- The preimage used to select the assigned Aubert row and its member. -/
def preimage : JacquetPreimage S.q τ :=
  JacquetPreimage.ofResidual τ.transpose.ψ rfl S.residual

/-- Transport the smaller Arthur parameter to the fixed Weil coordinates. -/
def rank (φ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) S.q.residual.G.degree) :
    JacquetRank T₀ S.q :=
  let j : Fin S.q.t := ⟨0,by rw [S.one]; decide⟩
  JacquetRank.ofResidual T₀ S.q S.change S.one j (S.block j) φ

end Smaller

omit [DecidableEq W] in
private theorem empty_of_zero (hz : τ.key.G.degree = 0) : TableOcc.param L τ = 0 := by
  have h := B.degree τ.key
  rw [hz] at h
  simp only [ECR.Catalog.dimension,ECR.Parameter.blocks,ECR.Catalog.expand,τ.good,
    Multiset.map_zero, zero_add, add_zero, Multiset.map_map] at h
  have : IsEmpty (B.P τ.key).I := by
    refine ⟨fun j => ?_⟩
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem
      (show j ∈ (Finset.univ : Finset (B.P τ.key).I).val from Finset.mem_univ _)
    rw [hs,Multiset.map_cons,Multiset.sum_cons] at h
    have pos : 0 < B.C.dim ((B.P τ.key).block j) :=
      Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)
    exact (Nat.ne_of_gt (Nat.add_pos_left pos _)) h
  simp [TableOcc.param]

omit [DecidableEq W] in
/-- Read the alternatives in the restoration of the GL block. In the split
plane the original GL Arthur length is one and no derivative blocks remain. -/
theorem Drop.restore (H : Drop p τ) (T : StarKeyData X.D B p) (L : TableLabels B W)
    {y : Key K} (ret : τ.Retained p T.j y) :
    (X.D.b = 1 ∧ TableOcc.param L τ = 0) ∨ Nonempty (Smaller T τ) := by
  rcases ret.choice with ⟨h,_,_,ha⟩ | ⟨q,res,one,block⟩
  · refine .inl ⟨T.adim.symm.trans ha,empty_of_zero ?_⟩
    rw [h]
    rfl
  · refine .inr ⟨⟨y,q,res,ret.rank,one,block,?_⟩⟩
    rw [res]
    exact H.strict

variable (range : StandardRange B)
    (det : K = none → B.C.det (B.P τ.transpose).blocks = B.C.det (B.P p.residual).blocks)

include A range det in
/-- The actual derivative in (a) supplies either the endpoint conditions or
a strictly smaller presentation with the same GL block. -/
theorem restoreA (same : p.residual.G.SameFamily τ.key.G)
    (param : TableOcc.param L τ = residualA X.φ₀ C.ρ C.d C.t C.m) :
    (X.D.b = 1 ∧ residualA X.φ₀ C.ρ C.d C.t C.m = 0) ∨ Nonempty (Smaller T τ) := by
  have H := dropA R A C same param
  obtain ⟨y,ret⟩ := τ.retained_of_range p T.one T.j H.change range det
  rw [← param]
  exact H.restore (X := X) T L ret

include A range det in
/-- In (b) the bottom block survives, so the split-plane exception cannot occur. -/
theorem restoreB (same : p.residual.G.SameFamily τ.key.G) (hb : C.CaseB)
    (param : TableOcc.param L τ = residualB X.φ₀ C.ρ C.d C.m) : Nonempty (Smaller T τ) := by
  have H := dropB R A C same hb param
  obtain ⟨y,ret⟩ := τ.retained_of_range p T.one T.j H.change range det
  refine (H.restore (X := X) T L ret).resolve_left fun h => ?_
  have mem : (C.ρ,C.d) ∈ TableOcc.param L τ := by
    rw [param]
    exact (mem_residualB (ρ := C.ρ) (d := C.d) rfl
      (fun gt => hb.1.resolve_left (by omega))).mpr (C.mem C.d le_rfl C.dt rfl)
  rw [h.2] at mem
  exact Multiset.notMem_zero _ mem

end Langlands.Endoscopy.CoTempered.JacquetRetained
