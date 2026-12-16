import Langlands.Representation.RealReductive.VoganNilExtension
import Langlands.Representation.RealReductive.VoganWordCoefficients

/-! # Coinduction through the inverse image of a real parabolic -/

noncomputable section
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

abbrev onLevi (T : ModuleRep.{v,u,w} Q.parabolicPair) :=
  T.restrictAlong Q.leviSection Q.leviSection_isGeometric

/-- The operation of the nilradical on the restriction of a parabolic module. -/
def onNil (T : ModuleRep.{v,u,w} Q.parabolicPair) : Q.nilradical →ₗ[ℂ] Module.End ℂ T.Space :=
  T.lieAction.toLinearMap.comp Q.nilradical.subtype

private theorem act_bracket {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {E : Type*} [AddCommGroup E] [Module ℂ E] (a : L →ₗ⁅ℂ⁆ Module.End ℂ E) (X Y : L) (x : E) :
    a ⁅X,Y⁆ x = a X (a Y x) - a Y (a X x) := by
  rw [LieHom.map_lie]; rfl

theorem onNil_covariant (T : ModuleRep.{v,u,w} Q.parabolicPair) :
    ModuleRep.IsCovariantAction Q.leviNil (Q.onLevi T) (Q.onNil T) := by
  refine ⟨fun k N x => T.isGKModule.2.2.2 k N.val x, ?_⟩
  intro X N x
  exact (sub_add_cancel _ _).symm.trans
    (congrArg (· + T.lieAction N.val (T.lieAction (Q.leviToLie X) x))
      (act_bracket T.lieAction (Q.leviToLie X) N.val x).symm)

variable (P : ParabolicPair Q.levi.group)

abbrev onRealParabolic (W : ModuleRep.{v,u,w} (Q.mixedPair P)) :=
  W.restrictAlong (Q.mixedSection P) (Q.mixedSection_isGeometric P)

/-- The operation of the same ideal on an inverse image pair module. -/
def onMixedNil (W : ModuleRep.{v,u,w} (Q.mixedPair P)) : Q.nilradical →ₗ[ℂ] Module.End ℂ W.Space :=
  W.lieAction.toLinearMap.comp (Q.mixedNil P)

theorem onMixedNil_covariant (W : ModuleRep.{v,u,w} (Q.mixedPair P))
    (hi : P.realParabolicPairInclusion.IsGeometric) :
    ModuleRep.IsCovariantAction (Q.leviNil.restrictAlong P.realParabolicPairInclusion hi)
      (Q.onRealParabolic P W) (Q.onMixedNil P W) := by
  refine ⟨fun k N x => W.isGKModule.2.2.2 k (Q.mixedNil P N) x, ?_⟩
  intro X N x
  exact (sub_add_cancel _ _).symm.trans
    (congrArg (· + W.lieAction (Q.mixedNil P N) (W.lieAction (Q.mixedSectionLie P X) x))
      (act_bracket W.lieAction (Q.mixedSectionLie P X) (Q.mixedNil P N) x).symm)

/-- The real parabolic adjunction extends when its counit respects the nilradical. -/
theorem mixedAdjoint_of_real {W : ModuleRep.{v,u,w} (Q.mixedPair P)}
    {V : ModuleRep.{v,u,w} Q.parabolicPair} {c : V.Space →ₗ[ℂ] W.Space}
    (h : ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion
      (Q.onRealParabolic P W) (Q.onLevi V) c)
    (hn : ∀ N x, c (Q.onNil V N x) = Q.onMixedNil P W N (c x)) :
    ModuleRep.IsRightAdjointValue (Q.mixedInclusion P) W V c := by
  refine ⟨Q.mixedInclusion_isGeometric P,h.2.1,?_,?_⟩
  · intro X x
    obtain ⟨Y,N,rfl⟩ := Q.exists_mixedSection_add_nil P X
    rw [map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add]
    exact congrArg₂ (· + ·) (h.2.2.1 Y x) (hn N x)
  · intro T f hk hl
    obtain ⟨g,⟨hg,he⟩,hu⟩ := h.2.2.2 (Q.onLevi T) f hk (fun X => hl (Q.mixedSectionLie P X))
    have hgN : ∀ N x, g (Q.onNil T N x) = Q.onNil V N (g x) := by
      apply h.action_intertwines (Q.onNil_covariant V) (Q.onNil_covariant T) hg
      intro N x
      exact (LinearMap.congr_fun he (Q.onNil T N x)).trans ((hl (Q.mixedNil P N) x).trans
        ((congrArg (Q.onMixedNil P W N) (LinearMap.congr_fun he x).symm).trans (hn N (g x)).symm))
    refine ⟨g,⟨⟨hg.1,?_⟩,he⟩,fun g' h' => hu g' ⟨⟨h'.1.1,fun X => h'.1.2 (Q.leviToLie X)⟩,h'.2⟩⟩
    intro X x
    change g (T.lieAction X x) = V.lieAction X (g x)
    obtain ⟨Y,N,rfl⟩ := Q.exists_levi_add_nil X
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add]
    exact congrArg₂ (· + ·) (hg.2 Y x) (hgN N x)

/-- Coinduction may be realized by first coinducing in the Levi and then
lifting the action of the nilradical through the counit. -/
theorem exists_mixedAdjoint (W : ModuleRep.{v,u,max u v w} (Q.mixedPair P)) :
    ∃ (V : ModuleRep.{v,u,max u v w} Q.parabolicPair) (c : V.Space →ₗ[ℂ] W.Space),
      ModuleRep.IsRightAdjointValue (Q.mixedInclusion P) W V c ∧
      ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion
        (Q.onRealParabolic P W) (Q.onLevi V) c := by
  have hi : P.realParabolicPairInclusion.IsGeometric :=
    P.realParabolicZuckermanMap_isGeometric.comp P.realParabolicCoinductionMap_isGeometric
  obtain ⟨U,c,h⟩ := ModuleRep.exists_rightAdjointValue.{v,u,w,v,u} hi (Q.onRealParabolic P W)
  obtain ⟨b,hb,he⟩ := ModuleRep.IsRightAdjointValue.liftAction.{v,u,v,u,max v w,u}
    h Q.leviNil (fun _ _ h => h.1) (Q.onMixedNil P W) (Q.onMixedNil_covariant P W hi)
  have hb' : Q.IsNilAction U b := by
    refine ⟨hb,h.action_commutator hb (Q.onMixedNil P W) he Q.nilBracket Q.nilBracket_group
      Q.nilBracket_lie ?_⟩
    intro N M x
    exact act_bracket W.lieAction (Q.mixedNil P N) (Q.mixedNil P M) x
  let V := Q.extendByNil U b hb'
  have h' : ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion
      (Q.onRealParabolic P W) (Q.onLevi V) c := by
    have hL (X : Q.levi.group.complexLieAlgebra) : (Q.onLevi V).lieAction X = U.lieAction X :=
      Q.extendedAction_levi U b X
    refine ⟨hi,h.2.1,?_,?_⟩
    · intro X x
      rw [hL]
      exact h.2.2.1 X x
    · intro T f hk hl
      obtain ⟨g,⟨hg,eg⟩,hu⟩ := h.2.2.2 T f hk hl
      refine ⟨g,⟨⟨hg.1,?_⟩,eg⟩,?_⟩
      · intro X x
        rw [hL]
        exact hg.2 X x
      · rintro g' ⟨⟨hg'K,hg'L⟩,eg'⟩
        refine hu g' ⟨⟨hg'K,fun X x => ?_⟩,eg'⟩
        rw [← hL]
        exact hg'L X x
  refine ⟨V,c,Q.mixedAdjoint_of_real P h' ?_,h'⟩
  intro N x
  change c (Q.extendedAction U b N.val x) = _
  erw [Q.extendedAction_nil U b N]
  exact he N x

/-- Any counit for the inverse image inclusion is also a real parabolic
counit upon restriction to the Levi. -/
theorem realAdjoint_of_mixed {W : ModuleRep.{v,u,max u v w} (Q.mixedPair P)}
    {V : ModuleRep.{v,u,max u v w} Q.parabolicPair} {c : V.Space →ₗ[ℂ] W.Space}
    (h : ModuleRep.IsRightAdjointValue (Q.mixedInclusion P) W V c) :
    ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion
      (Q.onRealParabolic P W) (Q.onLevi V) c := by
  obtain ⟨D,e,hd,hr⟩ := exists_mixedAdjoint.{u,v,w} Q P W
  obtain ⟨p,⟨hp,ep⟩,_⟩ := hd.2.2.2 V c h.2.1 h.2.2.1
  obtain ⟨q,⟨hq,eq⟩,_⟩ := h.2.2.2 D e hd.2.1 hd.2.2.1
  have hp' : (Q.onLevi V).Intertwines (Q.onLevi D) p :=
    ⟨hp.1,fun X => hp.2 (Q.leviToLie X)⟩
  have hq' : (Q.onLevi D).Intertwines (Q.onLevi V) q :=
    ⟨hq.1,fun X => hq.2 (Q.leviToLie X)⟩
  have hqp : q.comp p = LinearMap.id := by
    refine (h.2.2.2 V c h.2.1 h.2.2.1).unique ⟨hq.comp hp,?_⟩
      ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,rfl⟩
    rw [← LinearMap.comp_assoc,eq,ep]
  refine ⟨hr.1,h.2.1,fun X => h.2.2.1 (Q.mixedSectionLie P X),?_⟩
  intro T f hk hl
  obtain ⟨g,⟨hg,eg⟩,hu⟩ := hr.2.2.2 T f hk hl
  refine ⟨q.comp g,⟨hq'.comp hg,?_⟩,?_⟩
  · rw [← LinearMap.comp_assoc,eq,eg]
  · rintro g' ⟨hg',eg'⟩
    have hpg : p.comp g' = g := by
      refine hu _ ⟨hp'.comp hg',?_⟩
      rw [← LinearMap.comp_assoc,ep,eg']
    rw [← hpg,← LinearMap.comp_assoc,hqp,LinearMap.id_comp]

end Langlands.RealReductive.VoganThetaParabolic
