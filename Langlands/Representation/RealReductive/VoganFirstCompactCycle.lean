import Langlands.Representation.RealReductive.VoganCompactCycles
import Langlands.Representation.RealReductive.VoganPairEstimate
import Langlands.Representation.RealReductive.VoganInfinitesimalEigenspace
import Langlands.Representation.Archimedean.InvariantPairingRepresentability

/-! # Compact cycle maps detected by a first derived value -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean HarishChandraPair ModuleRep ModuleCochainComplex RealReductiveGroup
open Langlands.Algebra.HarishChandra VoganLieResolution
attribute [local instance 100] LieRing.ofAssociativeRing
universe k r u v w z t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

section Untwist
variable {T : ModuleRep.{v,u,t} Q.parabolicPair}
  {W : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair}

/-- Remove the common determinant factor from an arrow to the standard input. -/
def untwistedArrow (g : T.arrows (Q.standardInput W)) : (Q.untwistedLevi T).arrows W := by
  refine ⟨g.val,?_,?_⟩
  · intro k x
    change T.Space at x
    refine (congrArg g.val (Q.untwistedLevi_group T k x)).trans ?_
    rw [map_smul,(arrows.intertwines g).1]
    change LinearMap.det (Q.nilModule.groupAction k⁻¹) •
      LinearMap.det (Q.nilModule.groupAction k) • W.groupAction k (g.val x) = _
    rw [smul_smul,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one,one_smul]
    rfl
  · intro X x
    change T.Space at x
    refine (congrArg g.val (Q.untwistedLevi_lie T X x)).trans ?_
    rw [map_sub,map_smul,(arrows.intertwines g).2]
    let y : W.Space := g.val x
    let c := (Q.onLevi Q.nilModule).detDifferential X
    change W.lieAction (Q.projection (Q.leviToLie X)) y + c • y - c • y = W.lieAction X y
    rw [Q.projection_leviToLie,add_sub_cancel_right]

theorem untwistedArrow_surjective (g : T.arrows (Q.standardInput W)) (hg : g ≠ 0)
    (hir : IsIrreducibleGKModule W.groupAction W.lieAction) :
    Function.Surjective (Q.untwistedArrow g).val := by
  have h := arrows.intertwines (Q.untwistedArrow g)
  exact InvariantPairing.surjective_of_isIrreducibleGKModule hir _ h.1 h.2
    (fun he => hg (Subtype.ext he))

end Untwist

variable (X : ModuleRep.{v,u,max u w} R.harishChandraPair)
  (hR : R.IsInnerType) (ψ : R.envelopingCenter →ₐ[ℂ] ℂ)
  (hX : HasSpecifiedInfinitesimalCharacter R X.lieAction ψ)
  {n : ℕ} {Y : ModuleRep.{v,u,z} R.harishChandraPair}
  {W : ModuleRep.{v,u,max u w} Q.levi.group.harishChandraPair}
  {I : ModuleCochainComplex.{v,u,max u w} Q.parabolicPair}
  {J : ModuleCochainComplex.{v,u,max u w} R.harishChandraPair}
include hR hX

set_option maxHeartbeats 800000 in
/-- Lower degree gives a compact type satisfying the grading bound.
In the original degree one can prescribe any type occurring in the irreducible input. -/
theorem first_compactCycleMap (hi : I.IsInjectiveResolution (Q.standardInput W))
    (hj : I.IsRightAdjointComplex Q.standardMap J) (hy : J.IsCohomology n Y)
    (he : ∀ m < n, J.IsExactAt m) (f : X.arrows Y) (hf : f ≠ 0)
    (χ : Q.levi.group.envelopingCenter →ₐ[ℂ] ℂ)
    (hχ : HasSpecifiedInfinitesimalCharacter Q.levi.group W.lieAction χ)
    {H : LieSubalgebra ℂ Q.levi.group.complexLieAlgebra} {ν : Module.Dual ℂ H}
    (hH : IsSplitCartan H) (hν : IsHarishChandraParameter H ν χ) (him : ImaginaryOnDerived ν)
    (hir : IsIrreducibleGKModule W.groupAction W.lieAction) :
    (∃ m < n, ∃ μ : VoganCompactType.{u,v,0} Q.levi.group,
      μ.MeetsGradingBound.{k,r} ∧ Nonempty (Q.CompactCycleMap (Q.nilComplex X) m μ)) ∨
    ∀ μ : VoganCompactType.{u,v,t} Q.levi.group, μ.OccursIn W →
      Nonempty (Q.CompactCycleMap (Q.nilComplex X) n μ) := by
  rcases Q.first_nilHomology_submodule X hR ψ hX hi hj hy he f hf χ hχ with
    ⟨m,hm,V,hn,hV,j,hj'⟩ | ⟨g,hg⟩
  · obtain ⟨μ,hb,i,hi'⟩ := exists_compactType_of_character.{k,r} V hn hH hν him hV
    let a := j.val.intertwiningMap_of_isIntertwiningMap _ _ (arrows.intertwines j).1
    have ho : μ.OccursIn (Q.untwistedLevi (Q.nilHomology X m)) := by
      refine ⟨a.comp i,fun e => hi' (Representation.IntertwiningMap.ext ?_)⟩
      apply LinearMap.ext
      intro x
      apply hj'
      exact (DFunLike.congr_fun e x).trans (map_zero j.val).symm
    obtain ⟨p,hp⟩ := VoganCompactType.exists_surjective_intertwiner_of_occursIn ho
    exact Or.inl ⟨m,hm,μ,hb,Q.compactCycleMap_of_projection _ _ μ p hp⟩
  · refine Or.inr ?_
    intro μ ho
    obtain ⟨p,hp⟩ := VoganCompactType.exists_surjective_intertwiner_of_occursIn ho
    let b := Q.untwistedArrow g
    let a := b.val.intertwiningMap_of_isIntertwiningMap _ _ (arrows.intertwines b).1
    exact Q.compactCycleMap_of_projection _ _ μ (p.comp a)
      (hp.comp (Q.untwistedArrow_surjective g hg hir))

end Langlands.RealReductive.VoganThetaParabolic
