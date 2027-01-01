import Langlands.Representation.RealReductive.VoganNilHomology
import Langlands.Representation.RealReductive.VoganCenterSeparation
import Langlands.Representation.RealReductive.VoganMixedAdjunction
import Langlands.Representation.RealReductive.VoganLieResolution
import Langlands.Representation.RealReductive.VoganThetaLeviInnerType
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement

/-! # The Levi center on the complex of nilradical coinvariants -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair ModuleRep ModuleCochainComplex
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

/-- Restrict the enveloping action along the inclusion of the Levi center. -/
def leviCenterAction (T : ModuleRep.{v,u,w} Q.parabolicPair) :
    Q.levi.group.envelopingCenter →ₐ[ℂ] Module.End ℂ T.Space :=
  (lift ℂ (T.lieAction.comp Q.leviToLie)).comp Q.levi.group.envelopingCenter.val

theorem leviCenterAction_natural {T : ModuleRep.{v,u,w} Q.parabolicPair}
    {U : ModuleRep.{v,u,z} Q.parabolicPair} {f : T.Space →ₗ[ℂ] U.Space}
    (hf : T.Intertwines U f) (a : Q.levi.group.envelopingCenter) (x : T.Space) :
    f (Q.leviCenterAction T a x) = Q.leviCenterAction U a (f x) :=
  VoganLieResolution.intertwines_lift (T.lieAction.comp Q.leviToLie)
    (U.lieAction.comp Q.leviToLie) f (fun b => hf.2 (Q.leviToLie b)) a.val x

theorem leviCenterAction_intertwines (hR : R.IsInnerType)
    {T : ModuleRep.{v,u,w} Q.parabolicPair} (ht : Q.nilIdeal.Trivial T)
    (a : Q.levi.group.envelopingCenter) : T.Intertwines T (Q.leviCenterAction T a) := by
  constructor
  · intro k x
    have h := rep_lift_eq Q.levi.group (Q.onLevi T).isGKModule k a.val x
    rw [innerTypeEnvelopingCenter A _ Q.levi.group (Q.levi_isInnerType hR) k.val a.val a.prop] at h
    exact h.symm
  · intro b x
    change Q.leviCenterAction T a (T.lieAction b x) = T.lieAction b (Q.leviCenterAction T a x)
    obtain ⟨c,N,rfl⟩ := Q.exists_levi_add_nil b
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply,ht N.val N.prop,ht N.val N.prop,
      add_zero,add_zero]
    have h := congrArg (lift ℂ (T.lieAction.comp Q.leviToLie))
      (Subalgebra.mem_center_iff.mp a.prop (ι ℂ c))
    rw [map_mul,map_mul,lift_ι_apply] at h
    exact LinearMap.congr_fun h.symm x

variable (X : ModuleRep.{v,u,max u w} R.harishChandraPair)

/-- Central operators on each term give a chain endomorphism of the coinvariants. -/
def nilCenterEnd (hR : R.IsInnerType) (a : Q.levi.group.envelopingCenter) :
    (Q.nilComplex X).ChainEnd where
  op m := ⟨_,Q.leviCenterAction_intertwines hR
    (Q.nilIdeal.trivial_coinvariants ((Q.standardResolution X).term m)) a⟩
  comm m := LinearMap.ext (Q.leviCenterAction_natural ((Q.nilComplex X).hd m) a)

theorem nilCenterEnd_boundary (hR : R.IsInnerType) (a : Q.levi.group.envelopingCenter)
    (m : ℕ) (ha : Q.leviCenterAction (Q.nilHomology X m) a = 0)
    (x : ((Q.nilComplex X).term m).Space) (hx : x ∈ (Q.nilComplex X).cycles m) :
    ((Q.nilCenterEnd X hR a).op m).val x ∈ LinearMap.range ((Q.nilComplex X).d m) := by
  let E := Q.nilComplex X
  let y : (E.cycleModule m).Space := ⟨x,(E.ker_outgoing m).ge hx⟩
  change Q.leviCenterAction (E.term m) a (E.inclusion m y) ∈ LinearMap.range (E.d m)
  rw [← Q.leviCenterAction_natural (E.inclusion_intertwines m),← E.toHomology_eq_zero,
    Q.leviCenterAction_natural (E.toHomology_intertwines m)]
  exact LinearMap.congr_fun ha _

variable {n : ℕ} {Y : ModuleRep.{v,u,z} R.harishChandraPair}
  {W : ModuleRep.{v,u,max u w} Q.levi.group.harishChandraPair}
  {I : ModuleCochainComplex.{v,u,max u w} Q.parabolicPair}
  {J : ModuleCochainComplex.{v,u,max u w} R.harishChandraPair}

/-- Detection by the first occurrence of the infinitesimal character of the twisted input. -/
theorem first_nilHomology_of_no_eigenvector (hR : R.IsInnerType)
    (hi : I.IsInjectiveResolution (Q.standardInput W))
    (hj : I.IsRightAdjointComplex Q.standardMap J) (hy : J.IsCohomology n Y)
    (he : ∀ m < n, J.IsExactAt m) (f : X.arrows Y) (hf : f ≠ 0)
    (χ : Q.levi.group.envelopingCenter →ₐ[ℂ] ℂ)
    (hχ : HasSpecifiedInfinitesimalCharacter Q.levi.group
      ((Q.standardInput W).lieAction.comp Q.leviToLie) χ)
    (hfin : ∀ m < n, FiniteDimensional ℂ (Q.leviCenterAction (Q.nilHomology X m)).range)
    (hmiss : ∀ m < n, ¬ ∃ x : (Q.nilHomology X m).Space, x ≠ 0 ∧
      ∀ a, Q.leviCenterAction (Q.nilHomology X m) a x = χ a • x) :
    ∃ g : (Q.nilHomology X n).arrows (Q.standardInput W), g ≠ 0 := by
  apply Q.first_nilHomology X hi hj hy he f hf
  intro m hm
  let : CommRing Q.levi.group.envelopingCenter := inferInstanceAs (CommRing
    (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q.levi.group.complexLieAlgebra)))
  obtain ⟨a,ha,hzero⟩ := (VoganCenterAction.separates_iff _ χ (hfin m hm)).mpr (hmiss m hm)
  refine ⟨Q.nilCenterEnd X hR a,?_,Q.nilCenterEnd_boundary X hR a m hzero⟩
  intro g
  apply LinearMap.ext
  intro x
  refine (Q.leviCenterAction_natural (arrows.intertwines g) a x).trans ?_
  have hone : Q.leviCenterAction (Q.standardInput W) a = 1 := by
    exact (hχ a).trans (by rw [ha,map_one])
  rw [hone,Module.End.one_apply]

end Langlands.RealReductive.VoganThetaParabolic
