import Langlands.Endoscopy.CoTempered.StarPresentationField

/-! # Passing from standard rows to marked presentations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind PacketCoordinates
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
universe u g r i o t v k a l e h

namespace StarCommonField
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    (A : StarCommonField.{u,g,r,i,o,t,v,k,l} B S)
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {x : Key K} {p : B.Presentation x} {N : p.Counts}

private theorem transfer {F F' : StarFactors.{u}} {e : V ≃ₜ* localWeilGroup F.F}
    {e' : V ≃ₜ* localWeilGroup F'.F} (hf : F' = F) (he : HEq e' e) (h : A.Fixes F e) :
    A.Fixes F' e' := by
  subst F'
  rwa [eq_of_heq he]

/-- Each marked good part produced by the deletion step stays in the domain:
its factors change only the residual degree and parameters, and its Weil and
segment representatives are those of the original mark. -/
theorem good_part {X : StarData.{u,g,r,i,o}} {T : StarKeyData X B p}
    {y : N.Occ} {H : StarMarked R S T N y} {P : RemovedParameters H}
    (hA : A.domain R H) (Z : GoodPartImage.{u,g,r,i,o,t,v,k,a,l,e,h} H P) :
    A.domain R Z.Y := by
  refine ⟨?_, Z.weil.trans hA.2.1, Z.segment.trans hA.2.2⟩
  exact A.transfer (F := Z.coord.factors Z.φ) (e := T.base) Z.factors Z.base hA.1

private theorem sources (src : StarSourceFieldStatement.{u,g,r,i,o,t,v,k,l})
    (L : PacketCoordinates B) (hx : B.Presents x) (hc : x.G.CoTempered x.ψ)
    (hone : p.t = 1) (j : Fin p.t) (N : p.Counts) (hr : A.Rows N j) (R : J.Operators)
    (d : (B.packet p.residual).Occ) :
    ∃ (I : StarInducing.{u,g,r,i,o,t,v,k} p) (Q : StarSource I S d),
      ExistenceInputs N S Q.ρ I.F.a I.F.b ∧ ∀ U : StarSelection R N Q,
        A.domain R U.mark ∧ ExistenceInputs N S U.mark.ρ U.X.factors.a U.X.factors.b := by
  obtain ⟨X,hex⟩ := hr d
  obtain ⟨I,Q,hj,hP,ha,hψ,hμ,hρ,_,_,_,hw,hs⟩ :=
    src A.M L A.C A.rep A.ext A.base A.ψF A.μ A.selfDual A.E p hx hc hone j d X
  have hb : I.F.b = ⟨_, B.C.arthurPos (p.gl j)⟩ := by
    subst j
    exact Subtype.ext I.adim.symm
  have h : ExistenceInputs N S Q.ρ I.F.a I.F.b := by rwa [hρ,ha,hb]
  refine ⟨I,Q,h,fun U => ⟨⟨?_, U.weil.trans hw, U.segment.trans hs⟩, ?_⟩⟩
  · exact A.transfer U.factors U.base ⟨hP,ha,hψ,hμ⟩
  · rwa [U.gl, U.factors]

end StarCommonField

set_option maxHeartbeats 3000000 in
theorem starPresentationField : StarPresentationFieldStatement.{u,g,r,i,o,t,v,k,a,l,e,h} := by
  intro field src red tensor V _ _ L G Λ S A coords range
  constructor
  · intro x p X T N y H hs good
    have ch : RankChange x.G p.residual.G := ⟨p.same,_,p.balance⟩
    exact (field red tensor A.M).2 T hs.2.1.1 (fun b => (range.sign _ _ ch b).symm)
      (L.presents _ _) (L.presents _ _) hs.1.2 good
  intro x hx p hone j₀ N hr comp d
  obtain ⟨I,Q,hex,h⟩ := A.sources src coords (L.presents _ _) hx.2 hone j₀ N hr (L.ops G.extension) d
  refine ⟨I,Q,hex,fun U => ⟨(h U).1,(h U).2,?_⟩⟩
  intro bad
  obtain ⟨P,induced,endpoint⟩ := comp.deletion U.mark (h U).1 (h U).2 bad
  exact ⟨⟨P,induced,endpoint,A.good_part (h U).1⟩⟩

end Langlands.Endoscopy.CoTempered
