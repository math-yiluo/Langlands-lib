import Langlands.Representation.RealReductive.VoganCoinvariantHomotopy
import Langlands.Representation.RealReductive.VoganLeviCenterAction
import Langlands.Representation.RealReductive.Vogan.ZuckermanInfinitesimalCharacter

/-! # Infinitesimal character through the center projection on nilradical homology -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair ModuleRep UniversalEnvelopingAlgebra
open Langlands.Algebra Langlands.Algebra.HarishChandra
open private centerDifference centerDifference_natural interp_centerDifference from
  Langlands.Representation.RealReductive.Vogan.ZuckermanInfinitesimalCharacter
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)
local notation "ZG" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)
local notation "ZL" => Subalgebra.center ℂ
  (UniversalEnvelopingAlgebra ℂ Q.levi.group.complexLieAlgebra)

/-- The unshifted parabolic congruence for an ambient-to-Levi center map. -/
def ProjectsCenter (p : R.envelopingCenter →ₐ[ℂ] Q.levi.group.envelopingCenter) : Prop :=
  ∀ z : R.envelopingCenter, z.val - LieEnvelopingEquiv.map Q.levi.complexInclusion (p z).val ∈
    generatorRightIdeal Q.ambientNilradical

variable (p : R.envelopingCenter →ₐ[ℂ] Q.levi.group.envelopingCenter) (hp : Q.ProjectsCenter p)

include hp in
theorem center_projection_apply (C : ModuleRep.{v,u,w} Q.intermediatePair)
    (W : ModuleRep.{v,u,w} Q.parabolicPair) (hW : Q.nilIdeal.Trivial W)
    (f : C.Space →ₗ[ℂ] W.Space)
    (hf : ∀ Y x, f (C.lieAction (Q.coinductionMap.lieHom Y) x) = W.lieAction Y (f x))
    (z : R.envelopingCenter) (x : C.Space) :
    f (lift ℂ C.lieAction z.val x) = Q.leviCenterAction W (p z) (f x) := by
  let D := lift ℂ C.lieAction
  have he : generatorRightIdeal Q.ambientNilradical ≤ LinearMap.ker
      (f.comp ((LinearMap.applyₗ (R := ℂ) x).comp D.toLinearMap)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨y,hy,rfl⟩,a,rfl⟩
    change f (lift ℂ C.lieAction (ι ℂ (Q.coinductionMap.lieHom y) * a) x) = 0
    rw [map_mul,Module.End.mul_apply,lift_ι_apply,hf,hW y hy]
  have h := LinearMap.mem_ker.mp (he (hp z))
  change f (D (_ - _) x) = 0 at h
  rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at h
  have ht := VoganLieResolution.intertwines_lift (C.lieAction.comp Q.levi.complexInclusion)
    (W.lieAction.comp Q.leviToLie) f (fun Y => hf (Q.leviToLie Y)) (p z).val x
  rw [lift_comp_apply] at ht
  exact h.trans ht

private theorem intermediate_nullAt (C : ModuleRep.{v,u,max u w} Q.intermediatePair)
    (hR : R.IsInnerType) (z : R.envelopingCenter) (a : ℂ)
    (ha : lift ℂ C.lieAction z.val = algebraMap ℂ (Module.End ℂ C.Space) a) (n : ℕ) :
    (Q.intermediateResolution C).NullAt n
      (centerDifference ((Q.intermediateResolution C).term n) z a) := by
  let E := Q.intermediateResolution C
  let f (j : ℕ) : (E.term j).arrows (E.term j) :=
    ⟨_,interp_centerDifference (E.term j) hR Q.levi.compactInclusion (fun _ _ => rfl) z a⟩
  apply E.nullAt_of_aug (Q.intermediateResolution_projective C) f
  · intro x
    have h := centerDifference_natural (X := E.term 0) (Y := C) E.aug
      (fun Y => E.haug.2 Y) z a
    have hc : centerDifference C z a = 0 := sub_eq_zero.mpr ha
    rw [hc,LinearMap.zero_comp] at h
    exact LinearMap.congr_fun h x
  · intro j x
    exact LinearMap.congr_fun (centerDifference_natural (X := E.term (j+1)) (Y := E.term j)
      (E.d j) (fun Y => (E.hd j).2 Y) z a) x

variable (X : ModuleRep.{v,u,max u w} R.harishChandraPair)
  (hR : R.IsInnerType) (ψ : R.envelopingCenter →ₐ[ℂ] ℂ)
  (hX : HasSpecifiedInfinitesimalCharacter R X.lieAction ψ)
include hp hR hX

theorem center_difference_boundary (n : ℕ) (z : R.envelopingCenter)
    (x : ((Q.nilComplex X).term n).Space) (hx : x ∈ (Q.nilComplex X).cycles n) :
    Q.leviCenterAction ((Q.nilComplex X).term n) (p z) x - ψ z • x ∈
      LinearMap.range ((Q.nilComplex X).d n) := by
  let C := X.restrictAlong Q.zuckermanMap Q.zuckermanMap_isGeometric
  let E := Q.intermediateResolution C
  let W := (Q.nilComplex X).term n
  let f : (E.term n).Space →ₗ[ℂ] W.Space := Q.nilIdeal.projection ((Q.standardResolution X).term n)
  have hs : Function.Surjective f := Q.nilIdeal.projection_surjective _
  obtain ⟨y,rfl⟩ := hs x
  have hb : f (centerDifference (E.term n) z (ψ z) y) ∈
      LinearMap.range ((Q.nilComplex X).d n) :=
    E.coinvariant_boundary_of_nullAt Q.coinductionMap Q.coinductionMap_isGeometric Q.nilIdeal
      (Q.intermediate_nullAt C hR z (ψ z) (hX z) n) y hx
  have he := Q.center_projection_apply p hp (E.term n) W
    (Q.nilIdeal.trivial_coinvariants ((Q.standardResolution X).term n)) f (fun _ _ => rfl) z y
  rw [centerDifference,LinearMap.sub_apply,map_sub,he,Module.algebraMap_end_apply,map_smul] at hb
  exact hb

/-- The projected ambient center acts on all homology groups through the initial character. -/
theorem nilHomology_center (n : ℕ) (z : R.envelopingCenter) (x : (Q.nilHomology X n).Space) :
    Q.leviCenterAction (Q.nilHomology X n) (p z) x = ψ z • x := by
  let E := Q.nilComplex X
  obtain ⟨y,rfl⟩ := E.toHomology_surjective n x
  have h : E.toHomology n (Q.leviCenterAction (E.cycleModule n) (p z) y - ψ z • y) = 0 := by
    rw [E.toHomology_eq_zero,map_sub,map_smul,Q.leviCenterAction_natural (E.inclusion_intertwines n)]
    exact Q.center_difference_boundary p hp X hR ψ hX n z _ (E.inclusion_mem n y)
  rw [map_sub,map_smul,Q.leviCenterAction_natural (E.toHomology_intertwines n),sub_eq_zero] at h
  exact h

theorem finite_nilHomology_center (hfin : (show ZG →ₐ[ℂ] ZL from p).Finite) (n : ℕ) :
    FiniteDimensional ℂ (Q.leviCenterAction (Q.nilHomology X n)).range :=
  VoganCenterAction.finite_range (B := ↥ZL) (A := ↥ZG)
    (Q.leviCenterAction (Q.nilHomology X n)) p hfin ψ (Q.nilHomology_center p hp X hR ψ hX n)

end Langlands.RealReductive.VoganThetaParabolic
