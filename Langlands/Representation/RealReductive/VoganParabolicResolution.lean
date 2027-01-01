import Langlands.Representation.RealReductive.VoganIntermediateResolution
import Langlands.Representation.RealReductive.VoganCoinductionExact
import Langlands.Representation.RealReductive.Vogan.CochainNullHomotopy

/-! # Projective restriction to the theta-stable parabolic pair -/
noncomputable section
set_option autoImplicit false
open Langlands.Archimedean.HarishChandraPair ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z u' v'

namespace Langlands.Archimedean.HarishChandraPair.ModuleRep
variable {K : Type u} [Group K] [TopologicalSpace K] {L : Type v} [LieRing L] [LieAlgebra ℂ L]
  {K' : Type u'} [Group K'] [TopologicalSpace K'] {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L']
  {P : HarishChandraPair K L} {Q : HarishChandraPair K' L'} {T : ModuleRep.{u',v',w} Q}

/-- Restriction retains the underlying exact sequence. -/
def TestResolution.restrictAlong (E : TestResolution T) (i : P.RelativePairHom Q)
    (hi : i.IsGeometric) : TestResolution (T.restrictAlong i hi) where
  term m := (E.term m).restrictAlong i hi
  d := E.d
  hd m := ⟨fun k => (E.hd m).1 (i.groupHom k),fun a => (E.hd m).2 (i.lieHom a)⟩
  aug := E.aug
  haug := ⟨fun k => E.haug.1 (i.groupHom k),fun a => E.haug.2 (i.lieHom a)⟩
  surj := E.surj
  exact_zero := E.exact_zero
  exact_succ := E.exact_succ

theorem isProjectiveTest_of_surjections
    (h : ∀ {X Y : ModuleRep.{u',v',z} Q} {p : X.Space →ₗ[ℂ] Y.Space},
      X.Intertwines Y p → Function.Surjective p →
      ∀ f : T.arrows Y, ∃ g : T.arrows X, p.comp g.val = f.val) :
    IsProjectiveTest.{u',v',w,z} T := by
  intro X Y p hp f hr
  have hi : X.Intertwines (rangeModule hp) p.rangeRestrict :=
    ⟨fun k x => Subtype.ext (hp.1 k x),fun a x => Subtype.ext (hp.2 a x)⟩
  have hf := arrows.intertwines f
  let t : T.arrows (rangeModule hp) := ⟨f.val.codRestrict _ hr,
    fun k x => Subtype.ext (hf.1 k x),fun a x => Subtype.ext (hf.2 a x)⟩
  obtain ⟨g,hg⟩ := h hi p.surjective_rangeRestrict t
  exact ⟨g,LinearMap.ext fun x => congrArg (LinearMap.range p).subtype (LinearMap.congr_fun hg x)⟩

end Langlands.Archimedean.HarishChandraPair.ModuleRep

namespace Langlands.RealReductive.VoganThetaParabolic
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R) (X : ModuleRep.{v,u,max u w} Q.intermediatePair)

set_option maxHeartbeats 800000 in
theorem projective_restrict_coinduction
    (hx : IsProjectiveTest.{v,u,max u w,max u w z} X) :
    IsProjectiveTest.{v,u,max u w,max u w z}
      (X.restrictAlong Q.coinductionMap Q.coinductionMap_isGeometric) := by
  apply isProjectiveTest_of_surjections
  intro V W p hp hs f
  have hv := Coinduced.isRightAdjointValue.{u,v,max w z} Q V
  have hw := Coinduced.isRightAdjointValue.{u,v,max w z} Q W
  obtain ⟨q,⟨hq,he⟩,_⟩ := hw.2.2.2 (Coinduced.moduleRep Q V) (p.comp (Coinduced.counit Q V))
    (fun k x => (congrArg p (hv.2.1 k x)).trans (hp.1 k _))
    (fun a x => (congrArg p (hv.2.2.1 a x)).trans (hp.2 a _))
  have hq' := Coinduced.surjective.{u,v,max w z} Q hv hw hp hq he hs
  obtain ⟨b,hb⟩ := (hw.arrowEquiv X).surjective f
  obtain ⟨a,ha⟩ := hx hq b (fun x => hq' (b.val x))
  refine ⟨hv.arrowEquiv X a,?_⟩
  have h : (Coinduced.counit Q W).comp b.val = f.val := congrArg Subtype.val hb
  change p.comp ((Coinduced.counit Q V).comp a.val) = f.val
  rw [← LinearMap.comp_assoc,← he,LinearMap.comp_assoc,ha,h]

/-- A resolution on the parabolic pair whose terms and differentials extend to
those of a projective resolution on the intermediate pair. -/
def parabolicResolution : TestResolution
    (X.restrictAlong Q.coinductionMap Q.coinductionMap_isGeometric) :=
  (Q.intermediateResolution X).restrictAlong Q.coinductionMap Q.coinductionMap_isGeometric

theorem parabolicResolution_projective (m : ℕ) :
    IsProjectiveTest.{v,u,max u w,max u w z} ((Q.parabolicResolution X).term m) :=
  Q.projective_restrict_coinduction _ (Q.intermediateResolution_projective X m)

end Langlands.RealReductive.VoganThetaParabolic
