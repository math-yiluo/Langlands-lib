import Langlands.Endoscopy.CoTempered.MixedComponentSourceFamily
import Langlands.Endoscopy.CoTempered.MixedComponentSelectFamilyProof
import Langlands.Endoscopy.CoTempered.MixedComponentEmbeddingFamilyProof

/-! # The inducing member on the smaller mixed group -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter MixedEndpoint MixedStandard
open Parameter.LocalKind Langlands.LocalFactor CommonClosure
open ECR.NegativePacking
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁

private theorem sourceFamily {V : Type t} [Group V] [TopologicalSpace V]
    {G H L : Index (Quadratic V)} (h : G.SameFamily H) (e : G.SameFamily L) :
    H.SameFamily L := by
  cases G <;> cases H <;> cases L <;> simp_all [Index.SameFamily]

private theorem sourceFacts {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V) {K : Option (Quadratic V)} {x : Key K}
    {G : Index (Quadratic V)} (packet : L.PacketInput G) (lt : x.G.degree < G.degree)
    (ind : LocalIndependenceStatement.{t,v,k,i,g,r,o}) :
    StarMixedFacts (L.ops K) x := by
  intro y hy
  cases y with
  | mk H eq ψ =>
    subst K
    have rel := packet.2 H (hy.trans_lt lt) ψ
    exact ⟨rel.1.1, ind.2 _ _, rel.1.2.2, rel.2⟩


private theorem sourceStep (a j : ℕ) :
    a < a+2*(j+1) ∧ (a+2*(j+1)) % 2 = a % 2 := by omega

set_option maxHeartbeats 2500000 in
theorem mixedComponentSourceFamily : MixedComponentSourceFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} := by
  intro ind V grp top L K Λ S W inst ok c C hc packet range cat names dual hρ hg P N
    realizes existence ψ inducingParam b size ρ z d I group td outside orders
  have facts := sourceFacts L (x := P.x) packet P.smaller ind
  have hx : P.p.residual.G.degree ≤ P.x.G.degree := by have := P.p.balance; omega
  have hy : P.q.residual.G.degree ≤ P.x.G.degree := by rw [P.group₀]; exact hx
  have hd : d.G.degree ≤ P.x.G.degree := by rw [group]; exact hy
  obtain ⟨px, ix, ex, _⟩ := facts _ hx
  obtain ⟨py, iy, ey, _⟩ := facts _ hy
  obtain ⟨A⟩ := mixedComponentSelectFamily c C hc I td (facts _ hd).1 py iy ey px ix ex
  obtain ⟨⟨φ,m,τ,Δ,coord,smaller,D,exchange,first,proj,allowed,stop,removed,rest,factors,tail,
    comp,models,unique⟩⟩ := orders A
  have E := mixedComponentEmbeddingFamily.{u,g,r,i,o,w,t,v,k,a,l,h} I A outside
  let pack : MixedStandard.Packing.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
      c C b ((L.table K).group P.p.residual) (((L.table K).packet P.p.residual).label A.occ) m τ :=
    ⟨smaller,D,exchange,
      fun j l h => first j l h (E.1 (C.d+2*(j+1)) (sourceStep C.d j).1 (sourceStep C.d j).2).2,
      E.2.2 (D 0 (word (count C) (steps C+1))) proj,allowed,stop,removed,rest,factors,tail,
      comp,models,unique⟩
  let j : Fin P.p.t := ⟨0, by rw [P.one]; omega⟩
  let rank : JacquetRank c.T P.p := ⟨P.change,P.one,j,P.gl j,ψ,φ,inducingParam⟩
  let J : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N A.occ :=
    { one := P.one
      j := j
      gl := P.gl j
      types := fun b => (range.sign _ _ P.change b).symm
      same := sourceFamily P.change.same c.T.same
      same₀ := sourceFamily P.change₀.same c.mark.ordinary.same
      field := c.T.field.atRank P.change.same
      field₀ := (c.T.field.atRank P.change.same).atRank P.p.same
      trace := (rank.inducing cat).gl
      ψ := ψ
      inducingParam := inducingParam
      φ := φ
      b := b
      size := size
      m := m
      τ := τ
      pack := pack
      dim := c.X.dim
      ρ := ρ
      Δ := Δ
      coord := coord
      realizes := realizes
      existence := existence }
  exact ⟨A,J,Eq.refl c.X.dim,HEq.refl ρ,Eq.refl ψ⟩

end Langlands.Endoscopy.CoTempered
