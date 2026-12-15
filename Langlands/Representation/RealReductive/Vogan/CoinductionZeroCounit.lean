import Langlands.Representation.RealReductive.Vogan.CoinductionZeroCohomology
import Langlands.Representation.RealReductive.Vogan.CoinductionInStages

/-! # The counit on an arbitrary realization of degree-zero cohomological induction -/
set_option autoImplicit false
noncomputable section
namespace Langlands.Archimedean.HarishChandraPair

universe u v u' v' u'' v'' w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {K'' : Type u''} [Group K''] [TopologicalSpace K'']
  {L'' : Type v''} [LieRing L''] [LieAlgebra ℂ L''] {S : HarishChandraPair K'' L''}

namespace ModuleRep
open private rightAdjointValue_postcompose from Langlands.Representation.RealReductive.Vogan.CoinductionZeroCohomology

private theorem inverse_map {V V' : ModuleRep.{u, v, w} P} (b : V.Space ≃ₗ[ℂ] V'.Space)
    (hb : V.Intertwines V' b.toLinearMap) : V'.Intertwines V b.symm.toLinearMap := by
  constructor
  · intro k x
    apply b.injective
    simpa only [LinearEquiv.coe_coe, b.apply_symm_apply] using! (hb.1 k (b.symm x)).symm
  · intro a x
    apply b.injective
    simpa only [LinearEquiv.coe_coe, b.apply_symm_apply] using! (hb.2 a (b.symm x)).symm

private theorem transport_value {i : P.RelativePairHom Q} {W : ModuleRep.{u,v,w} P}
    {V V' : ModuleRep.{u',v',w} Q} {c : V.Space →ₗ[ℂ] W.Space}
    (hc : IsRightAdjointValue i W V c) (b : V.Space ≃ₗ[ℂ] V'.Space)
    (hb : V.Intertwines V' b.toLinearMap) : IsRightAdjointValue i W V' (c.comp b.symm.toLinearMap) := by
  have ht := inverse_map b hb
  refine ⟨hc.1, fun k x => (congrArg c (ht.1 _ x)).trans (hc.2.1 k _),
    fun a x => (congrArg c (ht.2 _ x)).trans (hc.2.2.1 a _), ?_⟩
  intro T f hK hL
  obtain ⟨g, ⟨hg, he⟩, hu⟩ := hc.2.2.2 T f hK hL
  refine ⟨b.toLinearMap.comp g, ⟨hb.comp hg, ?_⟩, ?_⟩
  · ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, b.symm_apply_apply]
    exact LinearMap.congr_fun he x
  · rintro g' ⟨hg', he'⟩
    have h := hu (b.symm.toLinearMap.comp g') ⟨ht.comp hg', he'⟩
    rw [← h]
    ext x
    exact (b.apply_symm_apply (g' x)).symm

/-- Degree zero represents the ordinary right adjoint, with a counit obtained
by passing to kernels in the first square of the resolution. -/
theorem counit_of_derived_zero {i : P.RelativePairHom Q} {W : ModuleRep.{u,v,w} P}
    {X : ModuleRep.{u',v',w} Q} (h : IsDerivedRightAdjointValue i 0 W X) :
    ∃ c, IsRightAdjointValue i W X c := by
  obtain ⟨I,J,⟨_,a,ha,hi,hr,_⟩,⟨ε,hε,hd⟩,p,hp,hk,hK,hL⟩ := h
  let D := kerModule (I.d_intertwines 0)
  let C := kerModule (J.d_intertwines 0)
  let f : W.Space →ₗ[ℂ] D.Space := a.codRestrict _ fun x => hr ▸ LinearMap.mem_range_self a x
  have hf : W.Intertwines D f :=
    ⟨fun k x => Subtype.ext (ha.1 k x), fun A x => Subtype.ext (ha.2 A x)⟩
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨y,hy⟩ := (show x.val ∈ LinearMap.range a from hr.symm ▸ x.prop)
    exact ⟨y,Subtype.ext hy⟩
  let b := LinearEquiv.ofBijective f ⟨fun _ _ h => hi (congrArg Subtype.val h), hs⟩
  have hpi : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    rw [hk]
    ext x
    change x.val = 0 ↔ x = 0
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let e : C.Space ≃ₗ[ℂ] X.Space := LinearEquiv.ofBijective p ⟨hpi,hp⟩
  have he : C.Intertwines X e.toLinearMap :=
    ⟨fun k x => (hK k x).choose_spec, fun A x => (hL A x).choose_spec⟩
  have hC := coinductionKernels K L K' L' P Q i (I.term 0) (I.term 1) (J.term 0) (J.term 1)
    (I.d 0) (J.d 0) (ε 0) (ε 1) (I.d_intertwines 0) (J.d_intertwines 0) (hd 0) (hε 0) (hε 1)
  exact ⟨_,transport_value (rightAdjointValue_postcompose hC b.symm (inverse_map b hf)) e he⟩
end ModuleRep

/-- At degree zero the two-stage induction has a counit for restriction along
 the composite map of pairs. -/
def CoinductionZeroCounit (i : P.RelativePairHom Q) (j : Q.RelativePairHom S)
    (W : ModuleRep.{u,v,w} P) (X : ModuleRep.{u'',v'',w} S) : Prop :=
  IsCohomologicallyInducedFromTwist i j 0 W X →
    ∃ c, ModuleRep.IsRightAdjointValue (j.comp i) W X c

theorem coinductionZeroCounit (i : P.RelativePairHom Q) (j : Q.RelativePairHom S)
    (W : ModuleRep.{u,v,w} P) (X : ModuleRep.{u'',v'',w} S) : CoinductionZeroCounit i j W X := by
  rintro ⟨V,a,ha,hV⟩
  obtain ⟨b,hb⟩ := ModuleRep.counit_of_derived_zero hV
  exact ⟨a.comp b,coinductionInStages K L K' L' K'' L'' P Q S i j W V X a b ha hb⟩

#check CoinductionZeroCounit
end Langlands.Archimedean.HarishChandraPair
