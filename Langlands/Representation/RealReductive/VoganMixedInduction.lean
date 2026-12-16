import Langlands.Representation.RealReductive.VoganMixedAdjunction
import Langlands.Representation.RealReductive.VoganStandardComposite
import Langlands.Representation.RealReductive.Vogan.RealParabolicCoinductionExact

/-! # Exact coinduction through an inverse image and derived induction in stages -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair.ModuleCochainComplex
universe u v u' v' w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}

/-- Restriction preserves the spaces and differentials of the complex. -/
def restrictAlong (J : ModuleCochainComplex.{u',v',w} Q) (i : P.RelativePairHom Q)
    (hi : i.IsGeometric) : ModuleCochainComplex.{u,v,w} P where
  term n := (J.term n).restrictAlong i hi
  d := J.d
  d_intertwines n := ⟨fun k => (J.d_intertwines n).1 (i.groupHom k),
    fun X => (J.d_intertwines n).2 (i.lieHom X)⟩
  d_comp_d := J.d_comp_d

end Langlands.Archimedean.HarishChandraPair.ModuleCochainComplex

namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R) (P : ParabolicPair Q.levi.group)

/-- Direct inclusion of the inverse image pair in the ambient pair. -/
def mixedMap : (Q.mixedPair P).RelativePairHom R.harishChandraPair :=
  Q.standardMap.comp (Q.mixedInclusion P)

theorem mixedMap_isGeometric : (Q.mixedMap P).IsGeometric :=
  Q.standardMap_isGeometric.comp (Q.mixedInclusion_isGeometric P)

/-- Exactness follows by restricting both complexes to the Levi sections. -/
theorem mixed_exact {I : ModuleCochainComplex.{v,u,max u v w} (Q.mixedPair P)}
    {J : ModuleCochainComplex.{v,u,max u v w} Q.parabolicPair}
    (h : I.IsRightAdjointComplex (Q.mixedInclusion P) J)
    (he : ∀ n, LinearMap.range (I.d n) = LinearMap.ker (I.d (n+1))) :
    ∀ n, LinearMap.range (J.d n) = LinearMap.ker (J.d (n+1)) := by
  obtain ⟨c,hc,hd⟩ := h
  let D := I.restrictAlong (Q.mixedSection P) (Q.mixedSection_isGeometric P)
  let E := J.restrictAlong Q.leviSection Q.leviSection_isGeometric
  have hr : D.IsRightAdjointComplex P.realParabolicPairInclusion E :=
    ⟨c,fun n => realAdjoint_of_mixed.{u,v,w} Q P (hc n),hd⟩
  exact ParabolicPair.realParabolicCoinductionExact.{u,v,max v w} P D E hr he

/-- Coinduce through the inverse image first, then derive only the inclusion
of the theta-stable parabolic. This computes the direct derived functor. -/
theorem derived_mixed_iff {W : ModuleRep.{v,u,max u v w} (Q.mixedPair P)}
    {V : ModuleRep.{v,u,max u v w} Q.parabolicPair} {c : V.Space →ₗ[ℂ] W.Space}
    (hc : ModuleRep.IsRightAdjointValue (Q.mixedInclusion P) W V c)
    (n : ℕ) (X : ModuleRep.{v,u,z} R.harishChandraPair) :
    IsDerivedRightAdjointValue (Q.mixedMap P) n W X ↔
      IsDerivedRightAdjointValue Q.standardMap n V X := by
  let I := ModuleRep.injectiveResolution.{v,u,w} W
  have hi : I.IsInjectiveResolution W := ModuleRep.isInjectiveResolution.{v,u,w} W
  obtain ⟨J,hj⟩ := ModuleCochainComplex.exists_rightAdjointComplex.{v,u,v,u,w}
    (Q.mixedInclusion_isGeometric P) I
  obtain ⟨D,hd⟩ := ModuleCochainComplex.exists_rightAdjointComplex.{v,u,v,u,w}
    Q.standardMap_isGeometric J
  have hz := coinductionZeroCohomology _ _ _ _ I J hc hi hj
  have ht := mixed_exact.{u,v,w} Q P hj hi.2.choose_spec.2.2.2
  obtain ⟨h₁,h₂⟩ := coinductionDegreeZero _ _ _ _ _ _ _ _ _ (Q.mixedInclusion P) Q.standardMap
    W V _ I J D n hi hj ht hz hd (D.isCohomology n)
  exact ⟨fun h => h₁.of_equivalent (h₂.equivalent h), fun h => h₂.of_equivalent (h₁.equivalent h)⟩

theorem isStandardInduction_iff_mixed {W : ModuleRep.{v,u,max u v w} (Q.mixedPair P)}
    {V : ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair}
    {c : V.Space →ₗ[ℂ] W.Space}
    (hc : ModuleRep.IsRightAdjointValue (Q.mixedInclusion P) W (Q.standardInput V) c)
    (X : ModuleRep.{v,u,z} R.harishChandraPair) :
    Q.IsStandardInduction V X ↔ IsDerivedRightAdjointValue (Q.mixedMap P) Q.degree W X :=
  (isStandardInduction_iff_derived.{u,v,w,z} Q V X).trans
    (derived_mixed_iff.{u,v,w,z} Q P hc Q.degree X).symm

end Langlands.RealReductive.VoganThetaParabolic
