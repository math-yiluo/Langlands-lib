import Langlands.Endoscopy.CoTempered.StarReduction

/-! # Applying the good-parity induction to the selected occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
open scoped Classical

universe u g r i o w t v k a l d e h

set_option maxHeartbeats 800000 in
theorem starReduction : StarReductionStatement.{u,g,r,i,o,w,t,v,k,a,l,d,e,h} := by
  intro select existence removal gamma family ind chain scalar good values mixed one summand
    V _ _ K B J R Λ S W _ ok catalog steps x p N real z A Q inputs pure bad
  obtain ⟨s,X,T,H,P,factors,index,base,gl,segments,ordinary,occ,weil,segment,operator,diagram⟩ :=
    select existence R N real S z A Q inputs
  let U : StarSelection R N Q :=
    ⟨s,X,T,H,P,factors,index,base,gl,segments,ordinary,occ,weil,segment,operator,diagram⟩
  refine ⟨U, ?_⟩
  have solve {x' : Key K} {q : B.Presentation x'} {D : StarData.{u,g,r,i,o}}
      {T' : StarKeyData D B q} {N' : q.Counts} {y : N'.Occ} (M : StarMarked R S T' N' y)
      (hc : M.PureCoordinates W ok) : D.Equation := by
    obtain ⟨ho, blocks, parity, ⟨names⟩⟩ := hc
    exact family ind chain scalar good values mixed one summand R S W ok catalog steps
      T' M ho blocks parity names
  by_cases hp : (B.P p.residual).bad = 0
  · exact solve U.mark (pure U hp)
  obtain ⟨F⟩ := bad U hp
  rcases removal gamma U.mark F.P F.range catalog F.semisimple F.induced F.endpoint with
    ⟨⟨Z⟩⟩ | ⟨_,_,_,_,_,_,eqn⟩
  · exact Z.equation.mpr (solve Z.Y (F.coordinates Z))
  · exact eqn

end Langlands.Endoscopy.CoTempered
