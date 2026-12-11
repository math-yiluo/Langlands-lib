import Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction
import Langlands.Covering.CentralCoverEisensteinSeries
import Langlands.Covering.CentralCoverLeviCenterAnnihilation
import Langlands.Covering.CentralCoverPullbackRestriction

/-! # Rational invariance and central annihilators of covering Levi restrictions -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions RepresentationGrowth

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine U.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  {p : P ⟶ G} (iU : U ⟶ P) (l : M ⟶ P)
  {jU : parabolicUnipotentImage F p iU →* E} (hjU : IsUnipotentLift π σ _ jU)
  {d m N : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom) (hM : SmoothOfRelativeDimension m M.X.hom)
  (hcG : AdelicDifferentialCommutator F G hG) (hcM : AdelicDifferentialCommutator F M hM)
  (rho : MatrixRepresentation G (Fin N))

local notation "q" => (l ≫ p)
local notation "j" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F M G q)
local notation "a" => coverPullbackToAmbient π j
local notation "pM" => coverPullbackProjection π j
local notation "SM" => coverPullbackRationalLift q hσ
local notation "ZG" => AdelicEnvelopingCenter F G hG
local notation "ZM" => AdelicEnvelopingCenter F M hM
local notation "Γ" => parabolicCoverSubgroup σ iU l jU

omit [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine U.X.left]
  [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem hasModerateGrowth_coverPullbackRestriction (hN : 0 < N) (t : E) {f : E → ℂ}
    (hf : HasModerateGrowth rho π f) :
    HasModerateGrowth (rho.restrict q) pM (coverPullbackRestriction (π := π) q t f) := by
  obtain ⟨C, hC, r, h⟩ := hf
  let g (x : AdelicGroupPoints F G) : ℂ := (C * adelicSourceNorm F G rho x ^ r : ℝ)
  have hg (x : AdelicGroupPoints F G) : ‖g x‖ = C * adelicSourceNorm F G rho x ^ r := by
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg hC.le (Real.rpow_nonneg (adelicSourceNorm_pos F G rho hN x).le _)
  obtain ⟨B, hB, s, hbound⟩ :=
    moderateGrowth_leviPullback q (show HasModerateGrowthFunction F G rho g from
      ⟨C, hC, r, fun x => (hg x).le⟩) (π t)
  refine ⟨B, hB, s, fun x => (h (a x * t)).trans ?_⟩
  rw [map_mul, coverPullback_commutes, ← hg]
  exact hbound (pM x)

omit [IsAffine G.X.left] [IsAffine U.X.left]
  [IsTopologicalGroup E] in
private theorem coverEnvelopingValue_congr_restriction
    {E₀ : Type v} [Group E₀] [TopologicalSpace E₀] {π₀ : E₀ →* AdelicGroupPoints F M}
    {f g : E₀ → ℂ} (hf : IsSmoothFunction π₀ f) (hg : IsSmoothFunction π₀ g) (h : f = g)
    (D : AdelicEnvelopingAlgebra F M hM) (x : E₀) :
    coverEnvelopingValue hcM hf D x = coverEnvelopingValue hcM hg D x := by
  subst g
  rfl

/-- Fixed-level smooth parabolic functions with a common ambient cofinite central annihilator
restrict to rational-invariant moderate-growth functions with one cofinite Levi annihilator. -/
def CoverParabolicLeviRestrictionStatement : Prop :=
  have := ‹IsAffine U.X.left›;
  have := ‹IsTopologicalGroup E›
  have := hπ
  have := hjU
  IsConnectedReductive G → IsParabolicSubgroup p →
    LeviSubgroup.IsGeometricUnipotentRadical iU → IsRationalLeviSubgroup l →
    IsIso (subgroupMultiplication l iU) → 0 < N →
  ∀ (J : Ideal ZG), Module.Finite ℂ (ZG ⧸ J.restrictScalars ℂ) →
    ∃ (I : Ideal ZM), Module.Finite ℂ (ZM ⧸ I.restrictScalars ℂ) ∧
      ∀ (t : E) (L : Subgroup E) (hL : IsFiniteLevelSubgroup π L) (f : coverSmoothLevel π L),
      IsLeftInvariantUnder Γ f.val → HasModerateGrowth rho π f.val →
      (∀ w ∈ J, coverEnvelopingValue hcG (isSmoothFunction_of_coverSmoothLevel hL f) w.val = 0) →
      let fM := coverPullbackRestriction (π := π) q t f.val
      IsLeftInvariantUnder (MonoidHom.range SM) fM ∧ HasModerateGrowth (rho.restrict q) pM fM ∧
      IsRightInvariantUnder (coverPullbackLevel (π := π) q t L) fM ∧
      ∃ hfM : IsSmoothFunction pM fM, ∀ z ∈ I, coverEnvelopingValue hcM hfM z.val = 0

set_option maxHeartbeats 900000 in
theorem coverParabolicLeviRestriction :
    CoverParabolicLeviRestrictionStatement hπ hσ iU l hjU hG hM hcG hcM rho := by
  intro hred hp hU hLevi hmul hN J hJ
  let : IsClosedImmersion (l ≫ p).hom.hom.left := hLevi.isClosedSubgroup.comp hp.isClosedSubgroup
  let R := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p))
  let inc := Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F p iU)
  let lift := jU.comp inc
  have hLift : Continuous lift := hjU.continuous.comp (continuous_subtype_val.subtype_mk _)
  obtain ⟨I, hI, hAnn⟩ := coverLeviCenterAnnihilation F G P M U p iU l hred hp hU hLevi hmul
    d m hG hM hcG E π hπ lift hLift (fun u : R => hjU.lift (inc u)) J hJ
  refine ⟨I, hI, fun t L hL f hfΓ hfGrow hfAnn => ?_⟩
  let fM := coverPullbackRestriction (π := π) q t f.val
  have hfR : IsLeftInvariantUnder (MonoidHom.range SM) fM := by
    rintro _ ⟨b, rfl⟩ x
    change f.val (a (SM b * x) * t) = f.val (a x * t)
    rw [map_mul, coverPullbackToAmbient_rationalLift, mul_assoc]
    apply hfΓ
    apply Subgroup.mem_sup_right
    refine ⟨coverPullbackRationalMap q b, ?_, rfl⟩
    obtain ⟨c, hc⟩ := b.property
    exact ⟨c, congrArg j hc⟩
  obtain ⟨_, _, hRest⟩ := coverPullbackRestriction_smooth (π := π) q hG hM hcG hcM hπ t L hL
  obtain ⟨hfFix, hfM, hder⟩ := hRest f
  have hπM := coverPullback (π := π) q hπ
  refine ⟨hfR, hasModerateGrowth_coverPullbackRestriction l rho hN t hfGrow, hfFix,
    hfM, fun z hz => ?_⟩
  funext x
  let b := a x * t
  have hRightEq : (fun y => fM (y * x)) = coverPullbackRestriction (π := π) q b f.val := by
    funext y
    simp only [fM, coverPullbackRestriction_apply, b, map_mul, mul_assoc]
  obtain ⟨_, _, hRest'⟩ := coverPullbackRestriction_smooth (π := π) q hG hM hcG hcM hπ b L hL
  obtain ⟨_, hfM', hder'⟩ := hRest' f
  have hx := coverEnvelopingValue_rightTranslate_center hcM hLevi.isConnectedReductive hπM hfM z x 1
  rw [one_mul] at hx
  rw [← hx, coverEnvelopingValue_congr_restriction hM hcM _ hfM' hRightEq _ _, hder', map_one]
  apply hAnn z hz
  · intro u y
    change f.val ((lift u * y) * b) = f.val (y * b)
    rw [mul_assoc]
    exact hfΓ _ (Subgroup.mem_sup_left ⟨inc u, rfl⟩) _
  · intro w hw
    funext y
    rw [coverEnvelopingValue_rightTranslate_center hcG hred hπ
      (isSmoothFunction_of_coverSmoothLevel hL f), congrFun (hfAnn w hw)]
    rfl

end Langlands.Covering.CentralCover
