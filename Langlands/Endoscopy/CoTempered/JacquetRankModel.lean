import Langlands.Endoscopy.CoTempered.JacquetRank
import Langlands.Endoscopy.CoTempered.JacquetBlocks
import Langlands.Endoscopy.CoTempered.StarCases

/-! # The rank data of a Jacquet step from the smaller presentation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o w t v k

namespace JacquetRank

section Transport
variable {G : Type*} {H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {N : ℕ}

/-- Read the Weil coordinate of the source group through an isomorphism. -/
def sourceHom (e : G ≃ₜ* H) : ASource nonarchimedean H →* ASource nonarchimedean G where
  toFun x := ((e.symm x.1.1, x.1.2), x.2)
  map_one' := by
    change ((e.symm 1, (1 : SL₂)), (1 : SL₂)) = ((1, 1), 1)
    rw [map_one]
  map_mul' x y := by
    change ((e.symm (x.1.1 * y.1.1), x.1.2 * y.1.2), x.2 * y.2) =
      ((e.symm x.1.1 * e.symm y.1.1, x.1.2 * y.1.2), x.2 * y.2)
    rw [map_mul]

/-- An A-representation transported along an isomorphism of topological groups. -/
def transportA (e : G ≃ₜ* H) (ψ : ARep nonarchimedean G N) : ARep nonarchimedean H N := by
  refine ⟨ψ.val.comp (sourceHom e), ?_⟩
  have hw : aWeil (ψ.val.comp (sourceHom e)) = aWeil ψ.val ∘ e.symm := rfl
  obtain ⟨⟨hs, hc, ha⟩, hb⟩ := ψ.property
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro w
    rw [hw]
    exact hs (e.symm w)
  · rw [hw]
    exact hc.comp (map_continuous e.symm)
  · intro i j
    obtain ⟨p, hp⟩ := ha i j
    refine ⟨p, fun d a => ?_⟩
    rw [← hp d a]
    change (ψ.val ((e.symm 1, d), a)).val i j = (ψ.val ((1, d), a)).val i j
    rw [map_one]
  · unfold BoundedOnWeil
    rw [hw, e.symm.surjective.range_comp]
    exact hb

theorem transportA_apply (e : G ≃ₜ* H) (ψ : ARep nonarchimedean G N) (w : H) (d a : SL₂) :
    (transportA e ψ).val ((w, d), a) = ψ.val ((e.symm w, d), a) := rfl

end Transport

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}}

private theorem sameTrans {G H L : Index (Quadratic V)} (h : G.SameFamily H)
    (e : H.SameFamily L) : G.SameFamily L := by
  cases G <;> cases H <;> cases L <;> simp_all [Index.SameFamily]

private theorem sameSymm {G H : Index (Quadratic V)} (h : G.SameFamily H) : H.SameFamily G := by
  cases G <;> cases H <;> simp_all [Index.SameFamily]

private theorem sumOne {n : ℕ} (h : n = 1) (f : Fin n → ℕ) (j : Fin n) :
    (List.ofFn f).sum = f j := by
  subst h
  rw [List.sum_ofFn, Fin.sum_univ_one]
  exact congrArg f (Subsingleton.elim _ _)

/-- Two one-block presentations with the same GL block: a same-family
decrease of the residual degree by an even number is a rank change of the
ambient groups. -/
theorem change_of_residual (q : B.Presentation y) (hp : p.t = 1) (hq : q.t = 1)
    (i : Fin p.t) (j : Fin q.t) (block : q.gl j = p.gl i)
    (same : p.residual.G.SameFamily q.residual.G) {m : ℕ}
    (degree : p.residual.G.degree = q.residual.G.degree + 2 * m) : RankChange x.G y.G := by
  refine ⟨sameTrans (sameTrans p.same same) (sameSymm q.same), m, ?_⟩
  have bp := p.balance
  have bq := q.balance
  rw [sumOne hp _ i] at bp
  rw [sumOne hq _ j, block] at bq
  omega

section Degree
variable {W : Type w} [DecidableEq W]

/-- In (a) the residual degree drops by `2 dim ρ (m + (t - d)/2)` when the
smaller residual realizes `residualA`. -/
theorem degreeA (X : StarCaseData.{u,g,r,i,o,w} W) (T : StarKeyData X.D B p)
    (C : StarChain X.φ₀ X.p₀) (q : B.Presentation y)
    (lower : q.residual.G.degree =
      JacquetBlocks.dim X.dim (JacquetBlocks.residualA X.φ₀ C.ρ C.d C.t C.m)) :
    p.residual.G.degree = q.residual.G.degree + 2 * (X.dim C.ρ * (C.m + (C.t - C.d) / 2)) := by
  have hp : 0 < C.m := Multiset.count_pos.mpr (C.mem C.d le_rfl C.dt rfl)
  have h := JacquetBlocks.dim_residualA X.dim (φ := X.φ₀) (ρ := C.ρ) (d := C.d) (t := C.t)
    (m := C.m) rfl hp C.hd (C.mem C.t C.dt le_rfl C.parity) C.dt C.parity.symm
  rw [T.degree₀, ← X.degree, lower]
  change JacquetBlocks.dim X.dim X.φ₀ = _
  rw [h]
  ring

/-- In (b) the residual degree drops by `2 dim ρ (m - 1)` when the smaller
residual realizes `residualB`. -/
theorem degreeB (X : StarCaseData.{u,g,r,i,o,w} W) (T : StarKeyData X.D B p)
    (C : StarChain X.φ₀ X.p₀) (q : B.Presentation y)
    (lower : q.residual.G.degree =
      JacquetBlocks.dim X.dim (JacquetBlocks.residualB X.φ₀ C.ρ C.d C.m)) :
    p.residual.G.degree = q.residual.G.degree + 2 * (X.dim C.ρ * (C.m - 1)) := by
  have h := JacquetBlocks.dim_residualB X.dim (φ := X.φ₀) (ρ := C.ρ) (d := C.d)
    (m := C.m) rfl C.hd
  rw [T.degree₀, ← X.degree, lower]
  change JacquetBlocks.dim X.dim X.φ₀ = _
  rw [h]
  ring

/-- The rank change of (a). -/
theorem changeA (X : StarCaseData.{u,g,r,i,o,w} W) (T : StarKeyData X.D B p)
    (C : StarChain X.φ₀ X.p₀) (q : B.Presentation y) (one : q.t = 1) (j : Fin q.t)
    (block : q.gl j = p.gl T.j) (same : p.residual.G.SameFamily q.residual.G)
    (lower : q.residual.G.degree =
      JacquetBlocks.dim X.dim (JacquetBlocks.residualA X.φ₀ C.ρ C.d C.t C.m)) :
    RankChange x.G y.G :=
  change_of_residual q T.one one T.j j block same (degreeA X T C q lower)

/-- The rank change of (b). -/
theorem changeB (X : StarCaseData.{u,g,r,i,o,w} W) (T : StarKeyData X.D B p)
    (C : StarChain X.φ₀ X.p₀) (q : B.Presentation y) (one : q.t = 1) (j : Fin q.t)
    (block : q.gl j = p.gl T.j) (same : p.residual.G.SameFamily q.residual.G)
    (lower : q.residual.G.degree =
      JacquetBlocks.dim X.dim (JacquetBlocks.residualB X.φ₀ C.ρ C.d C.m)) :
    RankChange x.G y.G :=
  change_of_residual q T.one one T.j j block same (degreeB X T C q lower)

end Degree

/-- The rank data at a smaller one-block presentation `q` with the same GL
block. The Arthur parameter of the new inducing member is a representative
of the class of `q.residual`, read in the Weil coordinates of the original
data carried along the rank change; the ordinary parameter is given. -/
def ofResidual (T : StarKeyData D B p) (q : B.Presentation y) (change : RankChange x.G y.G)
    (one : q.t = 1) (j : Fin q.t) (block : q.gl j = p.gl T.j)
    (φπ₀ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) q.residual.G.degree) :
    JacquetRank T q where
  change := change
  one := one
  j := j
  block := block
  ψ₀ := transportA ((T.field.atRank change.same).atRank q.same).move q.residual.ψ.val.out
  φπ₀ := φπ₀
  inducingParam := by
    refine ⟨q.residual.ψ.val.out, Quotient.out_eq _, fun w d a => ?_⟩
    rw [transportA_apply, ContinuousMulEquiv.symm_apply_apply]

theorem ofResidual_ψ₀ (T : StarKeyData D B p) (q : B.Presentation y)
    (change : RankChange x.G y.G) (one : q.t = 1) (j : Fin q.t) (block : q.gl j = p.gl T.j)
    (φπ₀ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) q.residual.G.degree)
    (w : q.residual.G.Weil) (d a : SL₂) :
    (ofResidual T q change one j block φπ₀).ψ₀.val
      ((((T.field.atRank change.same).atRank q.same).move w, d), a) =
      q.residual.ψ.val.out.val ((w, d), a) := by
  change q.residual.ψ.val.out.val
    ((((T.field.atRank change.same).atRank q.same).move.symm
      (((T.field.atRank change.same).atRank q.same).move w), d), a) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

theorem ofResidual_φπ₀ (T : StarKeyData D B p) (q : B.Presentation y)
    (change : RankChange x.G y.G) (one : q.t = 1) (j : Fin q.t) (block : q.gl j = p.gl T.j)
    (φπ₀ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) q.residual.G.degree) :
    (ofResidual T q change one j block φπ₀).φπ₀ = φπ₀ := rfl

end JacquetRank
end Langlands.Endoscopy.CoTempered
