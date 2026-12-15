import Langlands.Representation.RealReductive.VoganDerivedBiproduct
import Langlands.Representation.RealReductive.VoganStandardExistence
import Langlands.Representation.RealReductive.Vogan.PrincipalSeries

/-! # Standard induction preserves finite direct sums -/

noncomputable section
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w w' i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {Q : VoganThetaParabolic R} {ι : Type i} [Fintype ι]
  {W : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair}
  {Z : ι → ModuleRep.{v,u,w} Q.levi.group.harishChandraPair}
  {V : ModuleRep.{v,u,w} Q.parabolicPair} {U : ι → ModuleRep.{v,u,w} Q.parabolicPair}
  {X : ModuleRep.{v,u,w'} R.harishChandraPair} {Y : ι → ModuleRep.{v,u,w'} R.harishChandraPair}

/-- Transport a linear map through trivializations of the two determinant twists. -/
def twistMap {W' : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair}
    {V' : ModuleRep.{v,u,w} Q.parabolicPair} (e : V.Space ≃ₗ[ℂ] W.Space)
    (f : V'.Space ≃ₗ[ℂ] W'.Space) (j : W'.Space →ₗ[ℂ] W.Space) : V'.Space →ₗ[ℂ] V.Space :=
  e.symm.toLinearMap.comp (j.comp f.toLinearMap)

theorem determinantTwist_directSum (hs : IsPairModuleDirectSum W Z)
    (hv : IsDeterminantTwist Q.projection Q.nilradical Q.ad_mem_nilradical Q.lie_mem_nilradical W V)
    (hu : ∀ a, IsDeterminantTwist Q.projection Q.nilradical Q.ad_mem_nilradical Q.lie_mem_nilradical
      (Z a) (U a)) : Nonempty (ModuleRep.Biproduct V U) := by
  obtain ⟨j,hj,hb⟩ := hs
  obtain ⟨e,hk,hl⟩ := hv
  choose f fk fl using hu
  let g (a : ι) := twistMap e (f a) (j a)
  have hg (a : ι) (x : (U a).Space) : e (g a x) = j a (f a x) := e.apply_symm_apply _
  refine ModuleRep.Biproduct.of_bijective g (fun a => ⟨?_,?_⟩) ?_
  · intro k x
    apply e.injective
    change e (g a _) = e (V.groupAction k _)
    rw [hg,hk,hg,fk,map_smul,(hj a).1]
    rfl
  · intro z x
    apply e.injective
    change e (g a _) = e (V.lieAction z _)
    rw [hg,hl,hg,fl,map_add,map_smul,(hj a).2]
    rfl
  · have he (x : ∀ a, (U a).Space) : e (∑ a, g a (x a)) = ∑ a, j a (f a (x a)) := by
      simp only [map_sum,hg]
    constructor
    · intro x y h
      have h' := congrArg e h
      change e (∑ a, g a (x a)) = e (∑ a, g a (y a)) at h'
      rw [he,he] at h'
      have heq := hb.1 (a₁ := fun a => f a (x a)) (a₂ := fun a => f a (y a)) h'
      exact funext fun a => (f a).injective (congrFun heq a)
    · intro x
      obtain ⟨y,hy⟩ := hb.2 (e x)
      refine ⟨fun a => (f a).symm (y a), e.injective ?_⟩
      rw [he]
      simpa only [LinearEquiv.apply_symm_apply] using hy

theorem standard_directSum (hs : IsPairModuleDirectSum W Z)
    (hx : Q.IsStandardInduction W X) (hy : ∀ a, Q.IsStandardInduction (Z a) (Y a)) :
    IsPairModuleDirectSum X Y := by
  obtain ⟨V,hv,hX⟩ := hx
  choose U hu hY using hy
  obtain ⟨B⟩ := determinantTwist_directSum hs hv hu
  obtain ⟨C⟩ := B.cohomological hX hY
  exact ⟨C.j,C.hj,C.bijective⟩

theorem exists_standard_directSum
    {W : ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair}
    {Z : ι → ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair}
    (hs : IsPairModuleDirectSum W Z) :
    ∃ (X : ModuleRep.{v,u,max u v w} R.harishChandraPair)
      (Y : ι → ModuleRep.{v,u,max u v w} R.harishChandraPair), Q.IsStandardInduction W X ∧
      (∀ a, Q.IsStandardInduction (Z a) (Y a)) ∧ IsPairModuleDirectSum X Y := by
  obtain ⟨X,hx⟩ := Q.exists_standardInduction W
  choose Y hy using fun a => Q.exists_standardInduction (Z a)
  exact ⟨X,Y,hx,hy,standard_directSum hs hx hy⟩

end Langlands.RealReductive.VoganThetaParabolic
