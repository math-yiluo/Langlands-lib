import Langlands.Analysis.FiniteSubspaceInterpolation
import Langlands.Covering.CentralCoverCompactProfiles
import Langlands.Covering.CentralCoverConstantTermDifferentiation
import Langlands.Covering.CentralCoverParabolicConstantTermInvariance
import Langlands.Covering.CentralCoverSmoothLevelAction
import Langlands.Global.AdelicRepresentationHeightExhaustion

/-! # Constant terms preserve fixed profiles on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
open Langlands.Automorphic.GroupSchemeFunctions RepresentationGrowth

section Growth

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {E : Type v} [Group E] {π : E →* AdelicGroupPoints F G}
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "height" => adelicHeight F G rho

/-- Moderate growth is equivalent to a bound by a nonnegative power of the matrix height. -/
theorem coverModerateGrowth_iff_heightBound (hN : 0 < N) (f : E → ℂ) :
    HasModerateGrowth rho π f ↔
      ∃ (C r : ℝ), 0 < C ∧ 0 ≤ r ∧ ∀ x, ‖f x‖ ≤ C * height (π x) ^ r := by
  let scale : ℝ := (N : ℝ) ^ (∑ w : NumberField.InfinitePlace F, w.mult)
  have hscale : 0 < scale := pow_pos (by exact_mod_cast hN) _
  have hnorm (x : E) : height (π x) = scale * adelicSourceNorm F G rho (π x) :=
    adelicHeight_eq_scalar_mul_sourceNorm F G rho _
  constructor
  · rintro ⟨C, hC, r, hr⟩
    let M := C * (scale⁻¹) ^ r
    have hM : 0 < M := mul_pos hC (Real.rpow_pos_of_pos (inv_pos.mpr hscale) _)
    refine ⟨M, max r 0, hM, le_max_right _ _, fun x => (hr x).trans ?_⟩
    have h1 := one_le_adelicHeight F G rho hN (π x)
    have he : adelicSourceNorm F G rho (π x) = scale⁻¹ * height (π x) := by
      rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hscale.ne', one_mul]
    rw [he, Real.mul_rpow (inv_nonneg.mpr hscale.le) (zero_le_one.trans h1), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)) hM.le
  · rintro ⟨C, r, hC, _, h⟩
    refine ⟨C * scale ^ r, mul_pos hC (Real.rpow_pos_of_pos hscale _), r, fun x => (h x).trans_eq ?_⟩
    rw [hnorm, Real.mul_rpow hscale.le (adelicSourceNorm_pos F G rho hN _).le, mul_assoc]

/-- The moderate-growth functions form a complex submodule for a positive-rank representation. -/
def coverModerateGrowthSubmodule (hN : 0 < N) : Submodule ℂ (E → ℂ) where
  carrier := {f | HasModerateGrowth rho π f}
  zero_mem' := ⟨1, zero_lt_one, 0, fun _ => by simp⟩
  add_mem' {f g} hf hg := by
    obtain ⟨C, r, hC, hr, hF⟩ := (coverModerateGrowth_iff_heightBound rho hN f).mp hf
    obtain ⟨D, s, hD, hs, hG⟩ := (coverModerateGrowth_iff_heightBound rho hN g).mp hg
    refine (coverModerateGrowth_iff_heightBound rho hN _).mpr
      ⟨C + D, max r s, add_pos hC hD, hr.trans (le_max_left _ _), fun x => ?_⟩
    have h1 := one_le_adelicHeight F G rho hN (π x)
    calc
      ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
      _ ≤ C * height (π x) ^ r + D * height (π x) ^ s := add_le_add (hF x) (hG x)
      _ ≤ C * height (π x) ^ max r s + D * height (π x) ^ max r s :=
        add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)) hC.le)
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (le_max_right _ _)) hD.le)
      _ = _ := (add_mul ..).symm
  smul_mem' c f hf := by
    obtain ⟨C, r, hC, hr, hF⟩ := (coverModerateGrowth_iff_heightBound rho hN f).mp hf
    refine (coverModerateGrowth_iff_heightBound rho hN _).mpr
      ⟨(1 + ‖c‖) * C, r, mul_pos (by positivity) hC, hr, fun x => ?_⟩
    change ‖c * f x‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hF x) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans (one_le_adelicHeight F G rho hN _)) _)))

end Growth

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine U.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  {p : P ⟶ G} (iU : U ⟶ P) (l : M ⟶ P) [IsClosedImmersion (iU ≫ p).hom.hom.left]
  (jU : parabolicUnipotentImage F p iU →* E) (hjU : IsUnipotentLift π σ _ jU)
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "rad" => (iU ≫ p)
local notation "Urad" => SubgroupFunctor.range rad
local notation "R" => adelicPoints F G Urad
local notation "ΓU" => AdelicSubgroupPoints.rationalSubgroup F G Urad
local notation "Q" => AdelicSubgroupPoints.RationalQuotient F G Urad
local notation "ν" => normalizedRationalQuotientHaarMeasure F G Urad
local notation "lift" => coverRepresentedRadicalLift iU jU
local notation "CT" => coverSubgroupConstantTerm rad lift
local notation "Z" => AdelicEnvelopingCenter F G hsmooth
local notation "act" => coverSmoothLevelEnvelopingAction hπ hsmooth hcalc
local notation "height" => adelicHeight F G rho

/-- The constant term is a linear map on a rational-invariant fixed-level space, preserving
the level, central equations, compact profiles and moderate growth. -/
def CoverFixedProfileConstantTermStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hσ
  have := hjU
  LeviSubgroup.IsGeometricUnipotentRadical iU → 0 < N →
  ∀ (L : Subgroup E) (hL : IsFiniteLevelSubgroup π L)
    (K : Subgroup (InfiniteAdelicGroupPoints F G)) (J : Ideal Z)
    (W : Submodule ℂ (infiniteSubgroupPreimage π K → ℂ)), FiniteDimensional ℂ W →
  ∀ S : Submodule ℂ (coverSmoothLevel π L),
    (∀ f ∈ S, IsLeftInvariantUnder σ.range f.val) →
    (∀ f ∈ S, ∀ z ∈ J, act hL z.val f = 0) →
    (∀ f ∈ S, HasCoverCompactProfiles K W f.val) →
    (∀ f ∈ S, HasModerateGrowth rho π f.val) →
    ∃ C : S →ₗ[ℂ] coverSmoothLevel π L,
      (∀ f : S, (C f).val = CT f.val.val) ∧
      (∀ f : S, IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) (C f).val) ∧
      (∀ f : S, ∀ z ∈ J, act hL z.val (C f) = 0) ∧
      (∀ f : S, HasCoverCompactProfiles K W (C f).val) ∧
      (∀ f : S, HasModerateGrowth rho π (C f).val)

include hσ hjU in
set_option maxHeartbeats 2500000 in
/-- The fixed-profile constant-term map only uses invariance under rational
points of its parabolic. -/
theorem coverFixedProfileConstantTerm_of_rationalParabolic
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hN : 0 < N)
    (L : Subgroup E) (hL : IsFiniteLevelSubgroup π L)
    (K : Subgroup (InfiniteAdelicGroupPoints F G)) (J : Ideal Z)
    (W : Submodule ℂ (infiniteSubgroupPreimage π K → ℂ)) (hW : FiniteDimensional ℂ W)
    (S : Submodule ℂ (coverSmoothLevel π L))
    (hRat : ∀ f ∈ S, ∀ b : AdelicGroupPoints.rationalSubgroup F G, b.val ∈ rationalImage F p →
      ∀ e, f.val (σ b * e) = f.val e)
    (hAnn : ∀ f ∈ S, ∀ z ∈ J, act hL z.val f = 0)
    (hProf : ∀ f ∈ S, HasCoverCompactProfiles K W f.val)
    (hGrowth : ∀ f ∈ S, HasModerateGrowth rho π f.val) :
    ∃ C : S →ₗ[ℂ] coverSmoothLevel π L,
      (∀ f : S, (C f).val = CT f.val.val) ∧
      (∀ f : S, IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) (C f).val) ∧
      (∀ f : S, ∀ z ∈ J, act hL z.val (C f) = 0) ∧
      (∀ f : S, HasCoverCompactProfiles K W (C f).val) ∧
      (∀ f : S, HasModerateGrowth rho π (C f).val) := by
  classical
  let hj := isUnipotentLift_coverRepresentedRadicalLift iU jU hjU
  let hG := hU.isGeometricUnipotentRadical
  let hClosed : IsClosed (R : Set A) := isClosed_adelicPoints_range F G rad
  let : IsClosed (R : Set A) := hClosed
  let : LocallyCompactSpace R := hClosed.locallyCompactSpace
  let : CompactSpace Q := compactSpace_rationalQuotient_range_unipotent F rad hG.2.1 hG.2.2.1 hG.2.2.2.1
  let : BorelSpace Q := rationalQuotientBorelSpace F G Urad
  let : IsProbabilityMeasure ν := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G Urad
  let : FiniteDimensional ℂ W := hW
  have hInv (f : S) (b : ΓU) (x : E) : f.val.val (lift b.val * x) = f.val.val x := by
    have hb := rationalImage_comp_le iU p ((mem_rationalSubgroup_range_iff rad b.val).mp b.property)
    rw [hj.rational b.val (rationalImage_le_rationalSubgroup p hb)]
    exact hRat f.val f.property _ hb x
  let I (f : S) (x : E) := LeftCosetSpace.lift ΓU (fun u : R => f.val.val (lift u * x))
    (fun b u => by rw [map_mul, mul_assoc]; exact hInv f b _)
  have hI (f : S) (x : E) : CT f.val.val x = ∫ y : Q, I f x y ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => congrArg (I f x) (Quotient.out_eq y))
  have hInt (f : S) (x : E) : Integrable (I f x) ν := by
    have hCont : Continuous (I f x) := (LeftCosetSpace.continuous_iff ΓU).mpr
      (f.val.property.1.comp (hj.continuous.mul continuous_const))
    exact hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSmooth (f : S) :
      ∃ hf : IsSmoothFunction π (CT f.val.val),
        ∀ D : AdelicEnvelopingAlgebra F G hsmooth, coverEnvelopingValue hcalc hf D =
          CT (coverEnvelopingValue hcalc (isSmoothFunction_of_coverSmoothLevel hL f.val) D) := by
    obtain ⟨hf, hD, _⟩ := coverConstantTermDifferentiation F G U rad inferInstance E π d hsmooth hcalc
      hπ lift hj.continuous f.val.val (isSmoothFunction_of_coverSmoothLevel hL f.val) (hInv f)
    exact ⟨hf, hD⟩
  choose hf hD using hSmooth
  have hFix (f : S) : IsRightInvariantUnder L (CT f.val.val) := by
    intro b hb x
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    change f.val.val (lift (Quotient.out y) * (x * b)) = f.val.val (lift (Quotient.out y) * x)
    rw [← mul_assoc, f.val.property.2.2 _ hb]
  let t (f : S) : coverSmoothLevel π L := ⟨CT f.val.val, (hf f).1, (hf f).2.1, hFix f⟩
  let C : S →ₗ[ℂ] coverSmoothLevel π L :=
    { toFun := t
      map_add' f g := by
        apply Subtype.ext
        funext x
        change CT (f + g).val.val x = CT f.val.val x + CT g.val.val x
        rw [hI, hI, hI, ← integral_add (hInt f x) (hInt g x)]
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro y
        obtain ⟨u, rfl⟩ := LeftCosetSpace.mk_surjective ΓU y
        rfl
      map_smul' c f := by
        apply Subtype.ext
        funext x
        change CT (c • f).val.val x = c * CT f.val.val x
        rw [hI, hI, ← integral_const_mul]
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro y
        obtain ⟨u, rfl⟩ := LeftCosetSpace.mk_surjective ΓU y
        rfl }
  refine ⟨C, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro f
    exact coverParabolicConstantTermInvariance_of_rationalParabolic hπ hσ iU l jU hjU hU f.val.val f.val.property.1
      (hRat f.val f.property)
  · intro f z hz
    have hAnn₀ : coverEnvelopingValue hcalc (isSmoothFunction_of_coverSmoothLevel hL f.val) z.val = 0 := by
      funext x
      rw [← coverSmoothLevelEnvelopingAction_apply hπ hsmooth hcalc hL, hAnn f.val f.property z hz]
      rfl
    apply Subtype.ext
    funext x
    change coverEnvelopingValue hcalc (hf f) z.val x = 0
    rw [congrFun (hD f z.val) x, hAnn₀]
    simp [coverSubgroupConstantTerm]
  · intro f x
    let H := infiniteSubgroupPreimage π K
    let profile (y : Q) (k : H) := I f (x * k.val) y
    obtain ⟨n, nodes, w, hw, hInterp⟩ :=
      Langlands.Analysis.finiteSubspaceInterpolation H Unit (fun _ => W)
    have hWq (y : Q) : profile y ∈ W := by
      obtain ⟨u, rfl⟩ := LeftCosetSpace.mk_surjective ΓU y
      have he : profile (LeftCosetSpace.mk ΓU u) =
          fun k : H => f.val.val ((lift u * x) * k.val) := by
        funext k
        change f.val.val (lift u * (x * k.val)) = _
        rw [mul_assoc]
      rw [he]
      exact hProf f.val f.property (lift u * x)
    have hRec (y : Q) (k : H) : profile y k = ∑ i, w () i k * profile y (nodes i) := by
      have hb : profile y ∈ ⨆ (_ : Unit), W := (le_iSup (fun _ : Unit => W) ()) (hWq y)
      simpa using hInterp (profile y) hb k
    let c (i : Fin n) := ∫ y : Q, profile y (nodes i) ∂ν
    have hsum : (fun k : H => CT f.val.val (x * k.val)) = ∑ i, c i • w () i := by
      funext k
      rw [hI]
      change (∫ y : Q, profile y k ∂ν) = _
      simp_rw [hRec _ k]
      rw [integral_finsetSum _ (fun i _ => (hInt f (x * (nodes i).val)).const_mul _)]
      simp only [integral_const_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, profile, mul_comm]
    change (fun k : H => CT f.val.val (x * k.val)) ∈ W
    rw [hsum]
    exact W.sum_mem fun i _ => W.smul_mem _ (hw () i)
  · intro f
    obtain ⟨C₀, r, hC, hr, hBound⟩ :=
      (coverModerateGrowth_iff_heightBound rho hN f.val.val).mp (hGrowth f.val f.property)
    obtain ⟨B, hB, hRep⟩ := LeftCosetSpace.exists_isCompact_cover ΓU
    obtain ⟨n, hn⟩ := exists_nat_adelicHeight_bound_of_isCompact F G rho hN
      (hB.image (continuous_subtype_val : Continuous ((↑) : R → A)))
    let b : ℝ := 1 + n
    have hb : 0 < b := by positivity
    refine (coverModerateGrowth_iff_heightBound rho hN _).mpr
      ⟨C₀ * b ^ r, r, mul_pos hC (Real.rpow_pos_of_pos hb _), hr, fun x => ?_⟩
    change ‖CT f.val.val x‖ ≤ _
    rw [hI]
    refine (norm_integral_le_of_norm_le_const (C := C₀ * b ^ r * height (π x) ^ r)
      (Filter.Eventually.of_forall fun y => ?_)).trans_eq (by simp [Measure.real_def])
    obtain ⟨u, rfl⟩ := LeftCosetSpace.mk_surjective ΓU y
    obtain ⟨δ, hδ, hu⟩ := hRep u
    rw [← LeftCosetSpace.mk_subgroup_mul ΓU ⟨δ, hδ⟩ u]
    let v := δ * u
    change ‖f.val.val (lift v * x)‖ ≤ _
    have hv : height v.val ≤ b := (hn ⟨v, hu, rfl⟩).trans (by dsimp [b]; linarith)
    have h0 (a : A) : 0 ≤ height a := zero_le_one.trans (one_le_adelicHeight F G rho hN a)
    have hProd : height (π (lift v * x)) ≤ b * height (π x) := by
      rw [map_mul, hj.lift]
      exact (adelicHeight_mul_le F G rho hN _ _).trans (mul_le_mul_of_nonneg_right hv (h0 _))
    calc
      _ ≤ C₀ * height (π (lift v * x)) ^ r := hBound _
      _ ≤ C₀ * (b * height (π x)) ^ r :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h0 _) hProd hr) hC.le
      _ = _ := by rw [Real.mul_rpow hb.le (h0 _), mul_assoc]

theorem coverFixedProfileConstantTerm :
    CoverFixedProfileConstantTermStatement hπ hσ iU l jU hjU hsmooth hcalc rho := by
  intro hU hN L hL K J W hW S hRat hAnn hProf hGrowth
  exact coverFixedProfileConstantTerm_of_rationalParabolic hπ hσ iU l jU hjU hsmooth hcalc rho
    hU hN L hL K J W hW S (fun f hf b _ => hRat f hf _ ⟨b, rfl⟩) hAnn hProf hGrowth

end Langlands.Covering.CentralCover
