import Langlands.Endoscopy.CoTempered.MixedPlaneLift
import Langlands.Endoscopy.CoTempered.MixedSourceFamily
import Langlands.Endoscopy.CoTempered.MixedProductsFamily
import Langlands.Endoscopy.CoTempered.MixedAuxiliary
import Langlands.Endoscopy.CoTempered.JacquetBasis

/-! # The inducing member for the directly indexed inner plane -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedEndpoint
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open ECR.NegativePacking MixedStandard
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f
set_option maxHeartbeats 3000000

variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {names : MixedKeys.Names c} {dual : W → W}
    {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)) (N : P.p.Counts)
    {H : P.q.Counts} {base z : Key K}
    (A : MixedPlane (L.ops K) P.p N P.q H base z (MixedShift.replacement c.X C dual hρ hg).blocks)
    (I : MixedSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
      P.p.residual P.q.residual base A.d)

/-- Coordinates of the inducing product in the tower used for the Jacquet word. -/
def Product (s : MixedSelect.FamilySelected I) (D : Family.{g,max g r} c.X.D.inducing.group) : Prop :=
  Nonempty (JacquetProduct.{g,max g r,i,o,u,f,_,max g r} I.run.N c.inducingClass
    ⟨((L.table K).P P.p.residual).group,((L.table K).packet P.p.residual).label s.occ⟩
    C.d (C.m-1) (steps C) c.X.D.inducing (StarMember.ofKey (L.table K) P.p.residual s.occ)
    (D 0 (word (count C) (steps C+1))))

set_option maxHeartbeats 6000000 in
/-- The ordinary line, catalog and negative order at the smaller rank. The
product is attached to the very family used in the order. -/
structure Source (b : Λ) (U : c.blocks.WeilFamily) where
  range : StandardRange (L.table K)
  cat : BlockTraceCatalog (L.table K)
  realizes : (L.ops K).Realizes P.p N
  existence : ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b
  size : (S.deg b).val = c.X.dim C.ρ
  label : matrixConstituents (c.mark.ordinary.weil b) = {c.blocks.basis C.ρ}
  infinitesimal : JacquetGamma.Infinitesimal c.X.D.factors
  catalog : ∀ j, (∃ n, (j,n) ∈ c.X.φ₀) → ∀ (l m : ℕ+) w (d a : SL₂),
    Matrix.trace (((L.table K).block P.p.residual.G P.p.residual.field_eq (names.block (j,l,m))).val
      ((w,d),a)).val = Matrix.trace (arthurBlock (U.rep j) l m
        ((((c.T.field.atRank P.change.same).atRank P.p.same).move w,d),a))
  outside : ∀ e, 2 ≤ e → (C.ρ,e) ∉ TableOcc.param I.T.L I.swap.occ →
    I.T.jac C.ρ e (atom (TableOcc.code I.swap.occ)) = 0
  orders : ∀ s : MixedSelect.FamilySelected I,
    ∃ O : MixedSource.FamilyOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} s b U.rep,
    Product.{u,g,r,i,o,w,t,v,k,a,l,h,f} P N A I s
      (@MixedSource.FamilyOrder.D.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} V _ _ K (L.table K)
        (L.transfer K) Λ S (L.ops K) W _ ok c C dual hρ hg P.p.residual P.q.residual
        base A.d I s b U.rep O)

variable {P N A I} {b : Λ} {U : c.blocks.WeilFamily}

/-- All keys used for selection are below the original ambient degree. -/
theorem selection (select : MixedSelectFamilyStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h})
    (packet : L.PacketInput c.key.G) (hc : C.CaseC) (I : MixedSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h}
      c C dual hρ hg P.p.residual P.q.residual base A.d) : Nonempty (MixedSelect.FamilySelected I) := by
  have facts : StarMixedFacts (L.ops K) P.x := by
    intro y hy
    cases y with
    | mk G eq ψ =>
      subst K
      have rel := packet.2 G (hy.trans_lt P.smaller) ψ
      exact ⟨rel.1.1,localIndependence.2 _ _,rel.1.2.2,rel.2⟩
  have hp : P.p.residual.G.degree ≤ P.x.G.degree := by have := P.p.balance; omega
  have hq : P.q.residual.G.degree ≤ P.x.G.degree := by rw [P.group₀]; exact hp
  obtain ⟨px,ix,ex,-⟩ := facts _ hp
  obtain ⟨py,iy,ey,-⟩ := facts _ hq
  exact select c C hc I A.tempD (facts A.d (by rw [A.groupD]; exact hq)).1 py iy ey px ix ex

private theorem family {G H J : Index (Quadratic V)} (p : G.SameFamily H) (q : G.SameFamily J) :
    H.SameFamily J := by
  cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily]

namespace Source
private theorem step (d j : ℕ) : d < d+2*(j+1) ∧ (d+2*(j+1)) % 2 = d % 2 := by omega

set_option maxHeartbeats 5000000 in
/-- Retain the actual order, product and Weil family in the new inducing data. -/
theorem member (B : Source.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N A I b U)
    (embedding : MixedEmbeddingFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h}) (s : MixedSelect.FamilySelected I)
    (ψ : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E)
      P.p.residual.G.degree)
    (param : ∃ ψ₀, aClassOf ψ₀ = P.p.residual.ψ.val ∧ ∀ w d a,
      Matrix.trace (ψ₀.val ((w,d),a)).val = Matrix.trace
        (ψ.val ((((c.T.field.atRank P.change.same).atRank P.p.same).move w,d),a)).val) :
    ∃ M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N s.occ,
      M.b = b ∧ M.dim = c.X.dim ∧ HEq M.ρ U.rep ∧ M.ψ = ψ ∧
        MixedProducts.FamilyFirst.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f} s M := by
  obtain ⟨⟨φ,m,τ,Δ,coord,small,D,exchange,first,proj,allowed,stop,removed,rest,factors,tail,
    comp,models,unique⟩,prod⟩ := B.orders s
  have h := embedding I s B.outside
  let pack : MixedStandard.Packing.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
      c C b ((L.table K).group P.p.residual) (((L.table K).packet P.p.residual).label s.occ) m τ :=
    ⟨small,D,exchange,fun j l hj => first j l hj
      (h.1 (C.d+2*(j+1)) (step C.d j).1 (step C.d j).2).2,
      h.2.2 _ proj,allowed,stop,removed,rest,factors,tail,comp,models,unique⟩
  let j : Fin P.p.t := ⟨0,by rw [P.one]; decide⟩
  let Y : JacquetRank c.T P.p := ⟨P.change,P.one,j,P.gl j,ψ,φ,param⟩
  let M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N s.occ :=
   { one := P.one, j := j, gl := Y.block, types := fun q => (B.range.sign _ _ P.change q).symm
     same := family P.change.same c.T.same, same₀ := family P.change₀.same c.mark.ordinary.same
     field := c.T.field.atRank P.change.same
     field₀ := (c.T.field.atRank P.change.same).atRank P.p.same
     trace := (Y.inducing B.cat).gl, ψ := ψ, inducingParam := param
     φ := φ, b := b, size := B.size, m := m, τ := τ, pack := pack
     dim := c.X.dim, ρ := U.rep, Δ := Δ, coord := coord
     realizes := B.realizes, existence := B.existence }
  exact ⟨M,rfl,rfl,HEq.rfl,rfl,prod⟩

end Source
end Langlands.Endoscopy.CoTempered.MixedPlane
