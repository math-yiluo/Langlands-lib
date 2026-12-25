import Langlands.Endoscopy.CoTempered.StarFieldEquation
import Langlands.Endoscopy.Classification.LocalFactorsProof

/-! # Scalar induction with retained Fourier and segment data -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates MainDiagram
open scoped Classical
universe u g r i o w t v k a l e h f b j m n s n₁ f₁ j₁ q

namespace StarCommonField
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K}

private theorem single {n : ℕ} (f : Fin n → ℕ) (h : n = 1) (j : Fin n) :
    (List.ofFn f).sum = f j := by
  subst n
  fin_cases j
  simp

private theorem good_lt {p : B.Presentation x} {q : B.Presentation y} (h : GoodPart p q)
    (bad : (B.P p.residual).bad ≠ 0) : y.G.degree < x.G.degree := by
  have lt : q.residual.G.degree < p.residual.G.degree := by
    rw [← B.degree, ← B.degree, h.part]
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero bad
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hc
    have pos : 0 < B.C.dim c := Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)
    simp only [ECR.Parameter.blocks, ECR.Catalog.expand, ECR.Catalog.dimension, hs,
      Multiset.map_add, Multiset.map_cons, Multiset.sum_add, Multiset.sum_cons]
    omega
  let j : Fin p.t := ⟨0, h.one.symm ▸ Nat.zero_lt_one⟩
  let k : Fin q.t := ⟨0, h.one'.symm ▸ Nat.zero_lt_one⟩
  rw [p.balance, q.balance, single _ h.one j, single _ h.one' k, h.block j k]
  exact Nat.add_lt_add_right lt _

/-- The fixed field models identify the Weil groups at all keys with the same group. -/
private theorem ground_compatible {P : StarPlace.{u,t} V} (M : StarFieldModels P B) :
    GroundCompatible M.models := by
  intro x y w w'
  rw [← Subtype.val_inj, M.agrees, M.agrees, P.base.injective.eq_iff]

section
variable {Y : Type u} [Group Y] [TopologicalSpace Y]
    {ρ : ∀ b, ARep LocalKind.nonarchimedean Y (B.C.dim b)}

/-- Block models conjugate the Deligne action of a block at any key to that of the
fixed model, so its triviality does not depend on the key. -/
private theorem deligne_trivial_iff (R : B.BlockModels ρ) (x : Key K) (b : B.C.Block)
    (d : SL₂) :
    (ρ b).val ((1,d),1) = 1 ↔ (B.block x.G x.field_eq b).val ((1,d),1) = 1 := by
  obtain ⟨A, hA⟩ := R.compare x.G x.field_eq b
  have he := hA 1 d 1
  rw [map_one] at he
  constructor
  · intro h
    rw [h, Units.val_one, Matrix.toLin'_one] at he
    apply Units.ext
    apply Matrix.toLin'.injective
    apply A.conj.injective
    rw [← he, Units.val_one, Matrix.toLin'_one, LinearEquiv.conj_id]
  · intro h
    apply Units.ext
    apply Matrix.toLin'.injective
    rw [he, h, Units.val_one, Matrix.toLin'_one, LinearEquiv.conj_id]

/-- Co-temperedness passes from a presented key to the residual key of a presentation,
whose blocks are among those of the key. -/
private theorem residual_coTempered (R : B.BlockModels ρ) {x : Key K} (p : B.Presentation x)
    (hx : B.Presents x) (hr : B.Presents p.residual) (hc : x.G.CoTempered x.ψ) :
    p.residual.G.CoTempered p.residual.ψ := by
  apply (B.coTempered_iff_blocks _ hr).mpr
  intro b hb d
  rw [← deligne_trivial_iff R, deligne_trivial_iff R x]
  apply (B.coTempered_iff_blocks _ hx).mp hc b _ d
  rw [p.blocks]
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb)))
end
end StarCommonField

set_option maxHeartbeats 3500000 in
theorem starFieldEquation : StarFieldEquationStatement.{u,g,r,i,o,w,t,v,k,a,l,e,h,f,b,j,m,n,s,n₁,f₁,j₁,q} := by
  intro lem V _ _ L G hp U ha Λ S A coords range W dec labels rows x hx p one j₀ N real hr comp d
  obtain ⟨basis⟩ := labels
  obtain ⟨weil,source⟩ := lem.presentation lem.field lem.source lem.reducible lem.tensor L G A coords range
  obtain ⟨I,Q,ex,selected⟩ := source x hx p one j₀ N hr comp d
  obtain ⟨cat,li⟩ := lem.catalog coords A.M.models (StarCommonField.ground_compatible A.M)
  have co (y : Key G.extension) (hy : InRange G y) (q : (L.table G.extension).Presentation y) :
      q.residual.G.CoTempered q.residual.ψ :=
    StarCommonField.residual_coTempered A.M.models q (L.presents _ _) (L.presents _ _) hy.2
  let dom : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops G.extension) S := A.domain (L.ops G.extension)
  obtain ⟨steps⟩ := lem.branches lem.steps lem.initial lem.shape lem.direct lem.jacquet.2
    lem.jacquet.1 L G U ha hp S W dom li co rows
  have pure {y : Key G.extension} {q : (L.table G.extension).Presentation y}
      {X : StarData.{u,g,max g r,i,o}} {T : StarKeyData X (L.table G.extension) q}
      {M : q.Counts} {z : M.Occ} (H : StarMarked (L.ops G.extension) S T M z)
      (hs : starScope L G dom H) (good : ((L.table G.extension).P q.residual).bad = 0) :
      H.PureCoordinates W (starScope L G dom) := by
    obtain ⟨C,hC,⟨e⟩⟩ := weil H hs good
    exact ⟨hs,C,hC,⟨basis.trans e⟩⟩
  have remove (Y : StarSelection (L.ops G.extension) N Q)
      (bad : ((L.table G.extension).P p.residual).bad ≠ 0) :
      Nonempty (StarRemoval.{u,g,max g r,i,o,w,t,v,k,a,l,e,h} Y.mark W (starScope L G dom)) := by
    obtain ⟨D⟩ := (selected Y).2.2 bad
    refine ⟨⟨D.P,range,fun {n} => (lem.reducible Y.X.factors.F Y.X.factors.E n).1,
      D.induced,D.endpoint,?_⟩⟩
    intro Z
    have lt := (StarCommonField.good_lt Z.part bad).trans_le hx.bound
    exact pure Z.Y ⟨⟨Or.inr lt,Z.ambientCo⟩,D.domain Z⟩ Z.pure
  obtain ⟨Y,eqn⟩ := lem.reduction lem.select lem.existence lem.removal lem.gamma
    lem.induction.1 lem.induction.2 lem.chain lem.scalar lem.good lem.values lem.mixed lem.one
    lem.summand (L.ops G.extension) S W (starScope L G dom) cat steps N real d I Q ex
    (fun Y => pure Y.mark ⟨hx,(selected Y).1⟩) remove
  exact ⟨I,Q,Y,(selected Y).1,(selected Y).2.1,eqn⟩

end Langlands.Endoscopy.CoTempered
