import Langlands.Representation.RealReductive.VoganStandardDirectSum

/-! # Change of models and uniqueness in standard induction -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair
universe u v w w' z z'
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {X : ModuleRep.{u,v,w} P} {Y : ModuleRep.{u,v,w'} P} {Z : ModuleRep.{u,v,z} P}

namespace ModuleRep

theorem IsEquivalent.symm (h : X.IsEquivalent Y) : Y.IsEquivalent X := by
  obtain ⟨e,hk,hl⟩ := h
  refine ⟨e.symm,fun k y => e.injective ?_,fun a y => e.injective ?_⟩
  · change e (e.symm (Y.groupAction k y)) = e (X.groupAction k (e.symm y))
    rw [e.apply_symm_apply]
    exact ((hk k (e.symm y)).trans (congrArg (Y.groupAction k) (e.apply_symm_apply y))).symm
  · change e (e.symm (Y.lieAction a y)) = e (X.lieAction a (e.symm y))
    rw [e.apply_symm_apply]
    exact ((hl a (e.symm y)).trans (congrArg (Y.lieAction a) (e.apply_symm_apply y))).symm

theorem IsEquivalent.trans (h : X.IsEquivalent Y) (h' : Y.IsEquivalent Z) : X.IsEquivalent Z := by
  obtain ⟨e,hk,hl⟩ := h
  obtain ⟨f,hk',hl'⟩ := h'
  exact ⟨e.trans f,fun k x => (congrArg f (hk k x)).trans (hk' k (e x)),
    fun a x => (congrArg f (hl a x)).trans (hl' a (e x))⟩

end ModuleRep

namespace ModuleCochainComplex
variable {J : ModuleCochainComplex.{u,v,z'} P} {n : ℕ}

/-- Identify the quotient of cycles by boundaries with a given realization of cohomology. -/
def IsCohomology.equiv (h : J.IsCohomology n X) : (J.cohomologyModule n).Space ≃ₗ[ℂ] X.Space :=
  let p := h.choose
  have hp : LinearMap.ker p = J.cycleBoundaries n := h.choose_spec.2.1
  LinearEquiv.ofBijective ((J.cycleBoundaries n).liftQ p hp.ge) (by
    refine ⟨LinearMap.ker_eq_bot.mp ((J.cycleBoundaries n).ker_liftQ_eq_bot p hp.ge hp.le),?_⟩
    intro x
    obtain ⟨y,hy⟩ := h.choose_spec.1 x
    exact ⟨(J.cycleBoundaries n).mkQ y,hy⟩)

theorem IsCohomology.equivalent (h : J.IsCohomology n X) : (J.cohomologyModule n).IsEquivalent X := by
  refine ⟨h.equiv,fun k x => ?_,fun a x => ?_⟩
  · obtain ⟨y,rfl⟩ := (J.cycleBoundaries n).mkQ_surjective x
    obtain ⟨_,hy⟩ := h.choose_spec.2.2.1 k y
    exact hy
  · obtain ⟨y,rfl⟩ := (J.cycleBoundaries n).mkQ_surjective x
    obtain ⟨_,hy⟩ := h.choose_spec.2.2.2 a y
    exact hy

theorem IsCohomology.of_equivalent (h : J.IsCohomology n X) (he : X.IsEquivalent Y) :
    J.IsCohomology n Y := by
  obtain ⟨e,hk,hl⟩ := he
  obtain ⟨p,hp,hb,hk',hl'⟩ := h
  refine ⟨e.toLinearMap.comp p,e.surjective.comp hp,?_,fun k x => ?_,fun a x => ?_⟩
  · rw [← hb]
    ext x
    change e (p x) = 0 ↔ p x = 0
    exact e.map_eq_zero_iff
  · obtain ⟨hy,he⟩ := hk' k x
    exact ⟨hy,(congrArg e he).trans (hk k _)⟩
  · obtain ⟨hy,he⟩ := hl' a x
    exact ⟨hy,(congrArg e he).trans (hl a _)⟩

end ModuleCochainComplex
end Langlands.Archimedean.HarishChandraPair

namespace Langlands.RealReductive.VoganThetaParabolic.IsStandardInduction
open Langlands.Archimedean.HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {Q : VoganThetaParabolic R} {W Z : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair}
  {X : ModuleRep.{v,u,z} R.harishChandraPair} {Y : ModuleRep.{v,u,z'} R.harishChandraPair}

theorem of_equivalent (h : Q.IsStandardInduction W X) (he : X.IsEquivalent Y) :
    Q.IsStandardInduction W Y := by
  obtain ⟨V,hv,C,c,hc,I,J,hi,hj,hx⟩ := h
  exact ⟨V,hv,C,c,hc,I,J,hi,hj,hx.of_equivalent he⟩

theorem common_model (h : Q.IsStandardInduction W X) :
    ∃ X' : ModuleRep.{v,u,w} R.harishChandraPair, Q.IsStandardInduction W X' ∧ X'.IsEquivalent X := by
  obtain ⟨V,hv,C,c,hc,I,J,hi,hj,hx⟩ := h
  exact ⟨_,⟨V,hv,C,c,hc,I,J,hi,hj,J.isCohomology _⟩,hx.equivalent⟩

/-- Equivalent inputs in the same universe give equivalent standard inductions,
even if the outputs use different universes. -/
theorem equivalent (hx : Q.IsStandardInduction W X) (hy : Q.IsStandardInduction Z Y)
    (he : W.IsEquivalent Z) : X.IsEquivalent Y := by
  obtain ⟨X',hx',ex⟩ := hx.common_model
  obtain ⟨Y',hy',ey⟩ := hy.common_model
  obtain ⟨e,h⟩ := he
  have hs : IsPairModuleDirectSum Z (fun _ : Unit => W) := by
    refine ⟨fun _ => e.toLinearMap,fun _ => h,?_⟩
    simp only [Fintype.sum_unique,LinearEquiv.coe_coe]
    exact e.bijective.comp (Equiv.funUnique Unit W.Space).bijective
  obtain ⟨j,hj,hb⟩ := standard_directSum hs hy' (fun _ => hx')
  have hj' : Function.Bijective (j ()) := by
    simpa [Function.comp_def] using hb.comp (Equiv.funUnique Unit X'.Space).symm.bijective
  exact ex.symm.trans (ModuleRep.IsEquivalent.trans (Y := Y')
    ⟨LinearEquiv.ofBijective (j ()) hj',hj ()⟩ ey)

end Langlands.RealReductive.VoganThetaParabolic.IsStandardInduction
