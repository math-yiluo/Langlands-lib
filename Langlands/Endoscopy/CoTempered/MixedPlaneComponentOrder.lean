import Langlands.Endoscopy.CoTempered.MixedPlaneOrder
import Langlands.Endoscopy.CoTempered.MixedComponentSourceFamily
import Langlands.Endoscopy.CoTempered.MixedComponentProductsFamily

/-! # Preparing a split-plane member from a single component selection -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedScalar MixedEndpoint
open ECR.NegativePacking MixedStandard
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f
set_option maxHeartbeats 6000000

variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {A : MixedScalar.Coordinates L c C}
    (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)) (N : P.p.Counts)
    {base d : Key K} (I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h}
      c C id rfl rfl P.p.residual P.q.residual base d) (U : c.blocks.WeilFamily)

/-- The product is taken in the Jacquet tower of the selected inducing class. -/
def ComponentProduct (s : MixedComponentSelect.FamilySelected I)
    (D : Family.{g,max g r} c.X.D.inducing.group) : Prop :=
  Nonempty (JacquetProduct.{g,max g r,i,o,u,f,_,max g r} I.run.N c.inducingClass
    ⟨((L.table K).P P.p.residual).group,((L.table K).packet P.p.residual).label s.occ⟩
    C.d (C.m-1) (steps C) c.X.D.inducing (StarMember.ofKey (L.table K) P.p.residual s.occ)
    (D 0 (word (count C) (steps C+1))))

/-- The Jacquet product uses the very same order as the inducing standard module. -/
structure ComponentOrder where
  sel : MixedComponentSelect.FamilySelected I
  order : MixedComponentSource.FamilyOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} sel A.b U.rep
  product : ComponentProduct.{u,g,r,i,o,w,t,v,k,a,l,h,f} P I sel
    (@MixedComponentSource.FamilyOrder.D.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} V _ _ K (L.table K)
      (L.transfer K) Λ S (L.ops K) W _ ok c C id rfl rfl P.p.residual P.q.residual
      base d I sel A.b U.rep order)

namespace ComponentOrder
variable {P I U} (O : ComponentOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P I U)

/-- The marked member retains the chosen occurrence, ordinary line and first product. -/
structure Prepared where
  M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N O.sel.occ
  eq : M.b = A.b
  first : MixedComponentProducts.FamilyFirst.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f} O.sel M
  data : MixedMember.Prepared M U

private theorem family {G H J : Index (Quadratic V)} (p : G.SameFamily H) (q : G.SameFamily J) :
    H.SameFamily J := by
  cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily]

private theorem step (d j : ℕ) : d < d+2*(j+1) ∧ (d+2*(j+1)) % 2 = d % 2 := by omega

variable {N}

/-- Keep the selection fixed while choosing the representative of the parameter. -/
theorem prepare (embedding : MixedComponentEmbeddingFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h})
    (lem : MixedMember.Preparation.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁})
    (hc : C.CaseC) (range : StandardRange (L.table K)) (cat : BlockTraceCatalog (L.table K))
    (real : (L.ops K).Realizes P.p N)
    (existence : ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b)
    (outside : JacquetOccurrence.Outside I.T C.ρ I.swap.occ) : Nonempty (Prepared N O) := by
  obtain ⟨s,ord,prod⟩ := O
  let Q := fun M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N s.occ =>
    M.b = A.b ∧ MixedComponentProducts.FamilyFirst.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f} s M
  have aux := MixedMember.prepare lem hc P N (fun _ _ => rfl) (L.presents K c.pres.residual)
    (L.presents K P.p.residual) U A.H.infinitesimal A.H.line.source (catalog_of_coordinates P U) s.occ Q
  refine (aux ?_).elim fun M hm => ⟨⟨M,hm.1.1,hm.1.2,Classical.choice hm.2⟩⟩
  intro ψ param
  obtain ⟨φ,m,τ,Δ,coord,small,D,exchange,first,proj,allowed,stop,removed,rest,factors,tail,
    comp,models,unique⟩ := ord
  have h := embedding I s outside
  let pack : MixedStandard.Packing.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
      c C A.b ((L.table K).group P.p.residual) (((L.table K).packet P.p.residual).label s.occ) m τ :=
    ⟨small,D,exchange,fun j l hj => first j l hj
      (h.1 (C.d+2*(j+1)) (step C.d j).1 (step C.d j).2).2,
      h.2.2 _ proj,allowed,stop,removed,rest,factors,tail,comp,models,unique⟩
  let j : Fin P.p.t := ⟨0,by rw [P.one]; decide⟩
  let Y : JacquetRank c.T P.p := ⟨P.change,P.one,j,P.gl j,ψ,φ,param⟩
  let M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N s.occ :=
   { one := P.one, j := j, gl := Y.block, types := fun q => (range.sign _ _ P.change q).symm
     same := family P.change.same c.T.same, same₀ := family P.change₀.same c.mark.ordinary.same
     field := c.T.field.atRank P.change.same
     field₀ := (c.T.field.atRank P.change.same).atRank P.p.same
     trace := (Y.inducing cat).gl, ψ := ψ, inducingParam := param
     φ := φ, b := A.b, size := A.size, m := m, τ := τ, pack := pack
     dim := c.X.dim, ρ := U.rep, Δ := Δ, coord := coord
     realizes := real, existence := existence }
  exact ⟨M,rfl,HEq.rfl,rfl,rfl,prod⟩

end ComponentOrder
end Langlands.Endoscopy.CoTempered.MixedPlane
