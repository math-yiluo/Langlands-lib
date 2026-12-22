import Langlands.Endoscopy.Tempered.CriticalReadoutStatement

/-! # Independence of the choice of raw signs -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Simultaneous MokComponents Generic
open Langlands.Stabilization.StandardModel Langlands.Stabilization.Coefficient
open ParameterImage

universe j x c g v f h s a w y k r d b e u t U V

namespace WeakGlobalization.Signs.StandardProducts
variable {ι : Type j} [Fintype ι] {B : Signs ι} {A : B.Presentation.{j,x}} {cse : Regime}
    {N : Lifts.{x,c} (X A cse)} {F : Type f}
    {D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} N F} {C : ComponentTerms.{u,t}}
    (P : StandardProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D C)

private theorem same_class (i : X A cse) (a : B.raw) (ha : A.project a = i.val) :
    P.ρ (P.lift i) = P.ρ a := by
  rw [← sub_eq_zero, ← map_sub, P.reads.2.1, ← A.zero, map_sub, P.section_eq, ha, sub_self]

private theorem same_map (τ : B.raw →+ Additive P.ψ.Components)
    (ht : ReadsDeterminants P.det τ) : τ = P.ρ := by
  ext a
  obtain ⟨g, hg⟩ := P.det.onto (Multiplicative.ofAdd a)
  have he : (P.det.det g).toAdd = a := congrArg Multiplicative.toAdd hg
  rw [← he]
  exact (ht.2.2 g).trans (P.reads.2.2 g).symm

private theorem pure : PureAt A cse D C (fun a => P.comp (P.ρ a).toMul) := by
  refine ⟨fun i => P.comp (P.ρ (P.lift i)).toMul, P.test, ?_, P.products⟩
  intro i a ha
  exact congrArg (fun y => P.comp (Additive.toMul y)) (P.same_class i a ha)

end WeakGlobalization.Signs.StandardProducts

theorem criticalReadout : CriticalReadoutStatement.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} := by
  intro hc hs ht ι _ B A cse N F D C
  refine ⟨?_, ?_, ?_⟩
  · intro P l hl
    have he : (fun i => P.comp (P.ρ (l i)).toMul) =
        (fun i => P.comp (P.ρ (P.lift i)).toMul) := by
      funext i
      rw [P.same_class i (l i) (hl i)]
    rw [he]
    exact P.products
  · rintro ⟨P, hreg⟩
    let φ : Additive P.ψ.Components →+ Additive C.S := MonoidHom.toAdditive P.comp.toMonoidHom
    have hsur : Function.Surjective φ := P.comp.surjective
    have hinj : Function.Injective φ := P.comp.injective
    refine ⟨φ.comp P.ρ, hsur.comp P.reads.1, ?_, ?_, P.pure⟩
    · intro a
      rw [AddMonoidHom.comp_apply, ← map_zero φ, hinj.eq_iff, P.reads.2.1]
    · intro h a
      obtain ⟨J, hfin, ⟨hrot⟩, hell⟩ := hreg h
      obtain ⟨τ, hr, _, hgeom⟩ := hc hs ht P.ψ P.det
      have hcrit := (hgeom J hfin hrot).1 a
      rw [P.same_map τ hr] at hcrit
      exact (hell (P.ρ a).toMul).trans hcrit
  · rintro κ odd loc tag hlabels ⟨P, hloc⟩
    refine ⟨hlabels, ?_⟩
    have h : (fun a => P.comp (P.ρ a).toMul) =
        (fun a => loc (QuotientGroup.mk' _ (Signs.mokSignsOf tag a))) := by
      funext a
      rw [hloc a, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    rw [← h]
    exact P.pure

end Langlands.Endoscopy.Tempered
