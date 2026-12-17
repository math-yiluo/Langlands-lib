import Langlands.Representation.RealReductive.VoganBottomBound
import Langlands.Representation.RealReductive.VoganGradingSlices
import Langlands.Representation.RealReductive.VoganNilDifferential

/-! # Splitting the nilradical trace under the Cartan involution -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open RealGrading LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)
local notation "L" => R.complexLieAlgebra
local notation "θ" => R.complexLieCartan

/-- The part of the nilradical in the compact Lie algebra. -/
def compactNilSpace : Submodule ℂ R.kAlgebra :=
  Q.ambientNilradical.comap R.kAlgebra.toSubmodule.subtype

/-- The adjoint action of a compact Levi element on the compact nilradical. -/
def compactNilAd (Y : Q.levi.group.kAlgebra) : Module.End ℂ Q.compactNilSpace :=
  (ad ℂ _ (Q.compactLieInclusion Y)).restrict fun x hx =>
    Q.lie_mem_ambientNilradical Y.val x.val hx

private def nilSum : Q.compactNilSpace × Q.noncompactNilradical →ₗ[ℂ] Q.ambientNilradical where
  toFun z := ⟨z.1.val.val + z.2.val, Q.ambientNilradical.add_mem z.1.prop
    ((Q.mem_noncompactNilradical_iff _).mp z.2.prop).1⟩
  map_add' _ _ := Subtype.ext (add_add_add_comm _ _ _ _)
  map_smul' c z := Subtype.ext (smul_add c z.1.val.val z.2.val).symm

private theorem nilSum_bijective : Function.Bijective Q.nilSum := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ he
    have h : x.val.val + y.val = 0 := congrArg Subtype.val he
    have h' := congrArg (θ) h
    rw [map_add,R.mem_kAlgebra_iff_complexLieCartan.mp x.val.prop,
      ((Q.mem_noncompactNilradical_iff _).mp y.prop).2,map_zero] at h'
    have hz : (2 : ℂ) • x.val.val = 0 := by
      have hxy : x.val.val = y.val := sub_eq_zero.mp (by rwa [sub_eq_add_neg])
      rw [two_smul,hxy]
      rw [hxy] at h
      exact h
    have hx := (smul_eq_zero.mp hz).resolve_left (two_ne_zero' ℂ)
    rw [hx,zero_add] at h
    exact Prod.ext (Subtype.ext (Subtype.ext hx)) (Subtype.ext h)
  · rintro ⟨x,hx⟩
    have ht := Q.cartan_mem_ambientNilradical x hx
    have hk : (2 : ℂ)⁻¹ • (x + θ x) ∈ R.kAlgebra := by
      apply R.mem_kAlgebra_iff_complexLieCartan.mpr
      rw [map_smul,map_add,R.complexLieCartan_involutive x,add_comm]
    refine ⟨(⟨⟨_,hk⟩,Q.ambientNilradical.smul_mem _ (Q.ambientNilradical.add_mem hx ht)⟩,
      ⟨(2 : ℂ)⁻¹ • (x - θ x), (Q.mem_noncompactNilradical_iff _).mpr
        ⟨Q.ambientNilradical.smul_mem _ (Q.ambientNilradical.sub_mem hx ht),?_⟩⟩),Subtype.ext ?_⟩
    · rw [map_smul,map_sub,R.complexLieCartan_involutive x,← neg_sub x,smul_neg]
    · change (2 : ℂ)⁻¹ • (x + θ x) + (2 : ℂ)⁻¹ • (x - θ x) = x
      rw [← smul_add,show x + θ x + (x - θ x) = x + x by abel,← two_smul ℂ,
        inv_smul_smul₀ (two_ne_zero' ℂ)]

/-- The noncompact summand gives the infinitesimal transfer character. -/
theorem nilradical_trace_split (Y : Q.levi.group.kAlgebra) :
    LinearMap.trace ℂ _ (Q.nilradicalAd Y.val) =
      LinearMap.trace ℂ _ (Q.compactNilAd Y) + Q.transferTrace Y := by
  let e := LinearEquiv.ofBijective Q.nilSum Q.nilSum_bijective
  let T := (ad ℂ (L) (Q.levi.complexInclusion Y)).restrict (Q.lie_mem_noncompactNilradical Y)
  have he : Q.nilradicalAd Y.val = e.conj ((Q.compactNilAd Y).prodMap T) := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    exact Subtype.ext (lie_add (Q.levi.complexInclusion Y) x.val.val y.val)
  rw [he,LinearMap.trace_conj',LinearMap.trace_prodMap']
  rfl

namespace HasRootGeometry
variable {Q} {γ : VoganCharacterData R} (h : Q.HasRootGeometry γ.cartan γ.weight)
local notation "Z" => γ.compactGradingPoint
include h

theorem compactLevi_eq_ker : LinearMap.range Q.compactLieInclusion.toLinearMap =
    LinearMap.ker (ad ℂ R.kAlgebra (Z)) := by
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    have hm := LinearMap.mem_range_self Q.levi.complexInclusion.toLinearMap y.val
    rw [h.levi_eq_ker] at hm
    exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hm))
  · exact fun _ hx => h.compactLift (LinearMap.mem_ker.mp hx)

theorem compactNil_eq_positive : Q.compactNilSpace = positivePart (Z) := by
  let π : (L) →ₗ[ℂ] R.kAlgebra := ((2 : ℂ)⁻¹ • (LinearMap.id + (θ).toLinearMap)).codRestrict
    R.kAlgebra.toSubmodule fun x => by
      apply R.mem_kAlgebra_iff_complexLieCartan.mpr
      change θ ((2 : ℂ)⁻¹ • (x + θ x)) = (2 : ℂ)⁻¹ • (x + θ x)
      rw [map_smul,map_add,R.complexLieCartan_involutive x,add_comm]
  have hj (x : R.kAlgebra) : π x.val = x := by
    apply Subtype.ext
    change (2 : ℂ)⁻¹ • (x.val + θ x.val) = x.val
    rw [R.mem_kAlgebra_iff_complexLieCartan.mp x.prop,← two_smul ℂ,
      inv_smul_smul₀ (two_ne_zero' ℂ)]
  apply le_antisymm
  · intro x hx
    change x.val ∈ Q.ambientNilradical at hx
    rw [h.nil_eq_positive,positivePart] at hx
    rw [← hj x,positivePart]
    generalize x.val = y at hx ⊢
    induction hx using Submodule.iSup_induction' with
    | mem c y hy =>
      apply Submodule.mem_iSup_of_mem c
      rw [Module.End.mem_eigenspace_iff,ad_apply] at hy ⊢
      rw [← map_smul,← hy]
      apply Subtype.ext
      change ⁅(Z).val,(2 : ℂ)⁻¹ • (y + θ y)⁆ =
        (2 : ℂ)⁻¹ • (⁅(Z).val,y⁆ + θ ⁅(Z).val,y⁆)
      rw [lie_smul (R := ℂ) (2 : ℂ)⁻¹ (Z).val (y + θ y),lie_add,LieEquiv.map_lie,R.mem_kAlgebra_iff_complexLieCartan.mp (Z).prop]
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  · unfold compactNilSpace
    rw [h.nil_eq_positive,positivePart,positivePart]
    refine iSup_le fun c x hx => ?_
    exact Submodule.mem_iSup_of_mem c
      (Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)))

end HasRootGeometry
end Langlands.RealReductive.VoganThetaParabolic
