import Langlands.Endoscopy.CoTempered.MixedLiftFamily
import Langlands.Endoscopy.CoTempered.MixedLiftProof
import Langlands.Endoscopy.CoTempered.MixedAuxiliaryFamilyProof
import Langlands.Endoscopy.CoTempered.MixedBranchFamilyProof
import Langlands.Endoscopy.CoTempered.MixedSourceFamilyProof
import Langlands.Endoscopy.CoTempered.MixedEmbeddingFamilyProof
import Langlands.Endoscopy.CoTempered.MixedProductsFamilyProof
import Langlands.Endoscopy.CoTempered.MixedStandardProof
import Langlands.Endoscopy.CoTempered.MixedInsertionProof
import Langlands.Endoscopy.CoTempered.StarShapeProof

/-! # The lift at a selected occurrence in a fixed family

This file proves `MixedLiftFamilyStatement`, the construction of `StarLiftC` for the mixed
reduction in case (4c) of §7.6 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3),
when the selection data are those of `MixedSelect.FamilyInput`. The proof follows `mixedLift`
in `MixedLiftProof` and uses the family versions of the source, embedding, auxiliary, product
and branch statements. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedEndpoint
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open ECR.NegativePacking MixedStandard MainDiagram PairedExtension
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁

namespace MixedLift

/-- A block shape stated for `ρ` holds for any family `σ` of the same dimensions that is `HEq`
to `ρ`. -/
private theorem shapeAtBasis {Y : Type w} {F : StarFactors.{u}} {m n : Y → ℕ}
    {σ : ∀ b, LRep nonarchimedean (weilSubgroup F.F F.E) (m b)}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup F.F F.E) (n b)}
    (hm : m = n) (hρ : HEq σ ρ) {b : Y} {d : ℕ+} {j : ℕ}
    {A : ARep nonarchimedean (weilSubgroup F.F F.E) j}
    (hs : SimConj (fun t => (A.val t).val) (arthurBlock (ρ b) d 2)) :
    SimConj (fun t => (A.val t).val) (arthurBlock (σ b) d 2) := by
  subst n
  obtain rfl := eq_of_heq hρ
  exact hs

/-- The length `a + 2(j+1)` exceeds `a` and has the parity of `a`. -/
private theorem stepBounds (a j : ℕ) :
    a < a+2*(j+1) ∧ (a+2*(j+1)) % 2 = a % 2 := by omega

end MixedLift
open MixedLift

set_option maxHeartbeats 7200000 in
/-- The marked summand at the selected occurrence of the family, with its refined column and
paths and the good-type comparison, assembles a lift `StarLiftC`. -/
theorem mixedLiftFamily :
    MixedLiftFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} := by
  intro lem V grp top L K Λ S W inst ok c C hc packet range cat names dual hρ hg P N fixed
    real existence b size ρ H hm hr traces catalog norm H' z h' Z D I outside orders models
  let Q := fun (A : MixedSelect.FamilySelected I)
    (M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N A.occ) =>
      M.b = b ∧ MixedProducts.FamilyFirst.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f} A M
  have supply : ∀ (ψ : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E)
        P.p.residual.G.degree),
      (∃ ψ₀, aClassOf ψ₀ = P.p.residual.ψ.val ∧ ∀ w d a,
        Matrix.trace (ψ₀.val ((w,d),a)).val = Matrix.trace
          (ψ.val ((((c.T.field.atRank P.change.same).atRank P.p.same).move w,d),a)).val) →
      ∃ (A : MixedSelect.FamilySelected I) (M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
        c C P.p N A.occ), M.dim = c.X.dim ∧ HEq M.ρ ρ ∧ M.ψ = ψ ∧ Q A M := by
    intro ψ param
    have selected := mixedSourceFamily.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} lem.independent L c C hc packet
      range cat P N real existence ψ param b size ρ I D.groupD D.tempD outside
      (fun A => ⟨(orders A).choose⟩)
    obtain ⟨A,M₀,_,_,source⟩ := selected
    obtain ⟨⟨φ,m,τ,Δ,coord,smaller,U,exchange,first,proj,allowed,stop,removed,rest,factors,tail,
      comp,induced,unique⟩,prod⟩ := orders A
    have E := mixedEmbeddingFamily.{u,g,r,i,o,w,t,v,k,a,l,h} I A outside
    let pack : MixedStandard.Packing.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
        c C b ((L.table K).group P.p.residual) (((L.table K).packet P.p.residual).label A.occ) m τ :=
      ⟨smaller,U,exchange,
        fun j l h => first j l h (E.1 (C.d+2*(j+1)) (stepBounds C.d j).1 (stepBounds C.d j).2).2,
        E.2.2 (U 0 (word (count C) (steps C+1))) proj,allowed,stop,removed,rest,factors,tail,
        comp,induced,unique⟩
    let M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N A.occ :=
      { M₀ with
        φ := φ, b := b, size := size, m := m, τ := τ, pack := pack,
        dim := c.X.dim, ρ := ρ, Δ := Δ, coord := coord }
    exact ⟨A,M,rfl,HEq.rfl,source,rfl,prod⟩
  have aux := mixedAuxiliaryFamilyOfSource.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} lem.inducing lem.models
    lem.cancel starShape lem.tensor L c C hc P N fixed b ρ H hm hr traces catalog I Q supply
  obtain ⟨A,M,s,X,T,mark,paired,E,⟨line,first⟩,fac,kept,op,res,gen,key,occ,marked,shape,_⟩ := aux
  have atMark := models A M s X T mark paired E line first fac kept op res gen key occ marked shape
  have diagram := refinedAtSelected.{u,g,r,i,o,t,v,k,a,l,b₁,e₁,j₂,m₁,s₁}
    lem.one lem.residual lem.regular L mark paired op norm A.once' atMark.1
  obtain ⟨column,paths⟩ := diagram
  refine ⟨⟨P.x,P.y,z,P.p,N,⟨A.occ,s⟩,P.q,H',h',Z,dual,fixed,hg,X,E,T,mark,paired,op,column,paths,
    P.gl _,M.types,res,gen,P.degree,D,?_⟩⟩
  intro F good
  obtain ⟨second,U,⟨compare⟩,⟨table⟩⟩ := atMark.2 F good
  have hs := shapeAtBasis (F := c.X.D.factors) (σ := H.ρ) (ρ := ρ)
    (A := E.A) (b := C.ρ) hm hr shape
  exact mixedBranchFamily.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,f,j₁,z₂,uc,ul}
    lem.ambient mixedProductsFamily mixedStandard mixedInsertion lem.split lem.hatted lem.block lem.operators
    (D.action mark.realizes F) I U A M E mark hc fixed F P.group fac res marked kept b H line hs
    first second compare table

end Langlands.Endoscopy.CoTempered
