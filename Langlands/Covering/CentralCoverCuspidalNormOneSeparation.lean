import Langlands.Covering.CentralCoverAutomorphicCuspidalRapidDecay
import Langlands.Covering.CentralCoverLeviFibreCuspidality
import Langlands.Covering.CentralCoverNormOnePairingDetection
import Langlands.Covering.CentralCoverPositiveTorusCommutation
import Langlands.Covering.CentralCoverSmoothRightTranslation
import Langlands.Global.AdelicNormOneRetraction

/-! # Separation by cuspidal norm-one pairings on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open RepresentationGrowth PositiveRealTorus

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)

omit [IsAffineHom G.X.hom] in
include hπ in
/-- Every covering point factors as a norm-one point times a central lift of
a positive split centre point. -/
theorem exists_mul_central_coverNormOne (hG : IsConnectedReductive G) (x : E) :
    ∃ (m : coverNormOneSubgroup π) (b : E), b ∈ Subgroup.center E ∧ m.val * b = x := by
  obtain ⟨T, i, hs⟩ := exists_isSplitComponent G
  have hi : Function.Injective (characterRestrict i) :=
    characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hG hs
  have : (characterRestrict i).range.FiniteIndex :=
    characterRestrictionFiniteIndexStatement F G hG T i hs
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let t := positiveFactor F G T i hi I e (π x)
  obtain ⟨b, hb⟩ := hπ.surjective (positivePointMap F G T i t)
  have hb₁ : π b = map F T.toGrp G i t.val := hb
  have hm : x * b⁻¹ ∈ coverNormOneSubgroup π := by
    change π (x * b⁻¹) ∈ normOneSubgroup F G
    rw [map_mul, map_inv, hb]
    exact (normOneRightFactor F G T i hi I e (π x)).property
  refine ⟨⟨x * b⁻¹, hm⟩, b, Subgroup.mem_center_iff.mpr fun g => ?_, inv_mul_cancel_right x b⟩
  exact (positiveTorusLiftCommutation F G T i hs.1.1.1 E π hπ g
    (fun s => positivePointMap_commute F G T i hs.1.2 s (π g)) t b hb₁).eq.symm

omit [IsAffineHom G.X.hom] [IsTopologicalGroup E] in
/-- Right translation preserves intrinsic cuspidality. -/
theorem IsCoverCuspidal.rightTranslate {f : E → ℂ} (hf : IsCoverCuspidal π σ f) (b : E) :
    IsCoverCuspidal π σ (fun x => f (x * b)) := by
  intro P U p r _ _ hP hU hProper j hj
  funext x
  simpa only [coverSubgroupConstantTerm, mul_assoc, Pi.zero_apply] using
    congrFun (hf P U p r hP hU hProper j hj) (x * b)

include hπ hσ in
/-- Intrinsic cuspidality implies the vanishing of every proper standard
constant term of any compatible standard family. -/
theorem IsCoverCuspidal.isCuspidalAlong_top (fam : StandardParabolicFamily F G)
    (lifts : CoverStandardRadicalLifts fam π σ) {f : E → ℂ} (hf : IsCoverCuspidal π σ f) :
    lifts.IsCuspidalAlong fam.top f := by
  intro J hJ
  let p := fam.p J
  let iU := fam.iU J
  let u := iU ≫ p
  let : IsAffine (fam.U J).X.left := fam.affineU J
  let hu : IsClosedSubgroup u := fam.closedU J
  let : IsClosedImmersion u.hom.hom.left := hu
  have hU := fam.isUnipotentRadical J
  obtain ⟨j, hj, _⟩ := coverUnipotentLift F G (fam.U J) u hu hU.1.isUnipotent
    hu.locallyOfFiniteType E π σ hπ hσ
  have hproper : SubgroupFunctor.range p ≠ ⊤ := by
    intro hp
    apply hJ.not_ge
    apply (fam.le_iff_range_le fam.top J).mpr
    change SubgroupFunctor.range (fam.p fam.top) ≤ SubgroupFunctor.range p
    rw [hp]
    intro T x hx
    trivial
  rw [← lifts.coverSubgroupConstantTerm_eq_constantTerm hπ hσ u J
    (fam.range_radical_eq_standardUnipotent J) j hj]
  exact hf (fam.P J) (fam.U J) p iU (fam.isCompatible J).parabolic hU hproper j hj

variable {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
include hπ hN in
/-- Central right translation preserves automorphy with the original subgroup
of left invariance and archimedean compact subgroup. -/
theorem IsCoverAutomorphicFunctionOn.rightTranslate_of_mem_center
    (hG : IsConnectedReductive G) {Γ : Subgroup E} {K : Subgroup (InfiniteAdelicGroupPoints F G)}
    {f : E → ℂ} (hf : IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ K rho f)
    (b : E) (hb : b ∈ Subgroup.center E) :
    IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ K rho (fun x => f (x * b)) := by
  have hfSmooth := hf.2.1
  refine ⟨fun g hg x => ?_, hfSmooth.rightTranslate hπ b, ?_,
    hf.2.2.2.1.rightTranslate hcalc hG hπ hfSmooth b, ?_⟩
  · change f ((g * x) * b) = f (x * b)
    rw [mul_assoc, hf.1 g hg (x * b)]
  · let T := LinearMap.funLeft ℂ ℂ (fun x : E => x * b)
    let S := Submodule.span ℂ (Set.range fun k : infiniteSubgroupPreimage π K => fun x : E => f (x * k))
    have : FiniteDimensional ℂ S := hf.2.2.1
    have hS : Submodule.span ℂ (Set.range fun k : infiniteSubgroupPreimage π K =>
        fun x : E => f (x * k * b)) = S.map T := by
      dsimp only [S]
      rw [Submodule.map_span, ← Set.range_comp]
      apply congrArg (fun g : infiniteSubgroupPreimage π K → E → ℂ => Submodule.span ℂ (Set.range g))
      funext k x
      simp only [Function.comp_apply, T, LinearMap.funLeft_apply, mul_assoc]
      rw [Subgroup.mem_center_iff.mp hb k.val]
    unfold IsInfiniteSubgroupFinite
    rw [hS]
    infer_instance
  · obtain ⟨C, r, hC, hr, hBd⟩ := (coverModerateGrowth_iff_heightBound rho hN f).mp hf.2.2.2.2
    let H := adelicHeight F G rho
    have hH (x : E) : 0 < H (π x) := zero_lt_one.trans_le (one_le_adelicHeight F G rho hN _)
    refine (coverModerateGrowth_iff_heightBound rho hN _).mpr
      ⟨C * H (π b) ^ r, r, mul_pos hC (Real.rpow_pos_of_pos (hH b) _), hr, fun x => ?_⟩
    calc
      ‖f (x * b)‖ ≤ C * H (π (x * b)) ^ r := hBd _
      _ ≤ C * (H (π x) * H (π b)) ^ r := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hH _).le (by rw [map_mul]; exact adelicHeight_mul_le F G rho hN _ _) hr)
          hC.le
      _ = C * H (π b) ^ r * H (π x) ^ r := by
        rw [Real.mul_rpow (hH x).le (hH b).le]
        ring

local notation "Q" => CoverNormOneRationalQuotient hσ
local notation "μ" => coverNormOneQuotientMeasure hπ hσ
local notation "pair" => coverNormOnePairingIntegrand hσ

include hN in
/-- Intrinsic cuspidal tests are integrable against continuous rationally
invariant moderate-growth functions at every right translate. -/
theorem integrable_coverNormOnePairing_of_cuspidal
    (hG : IsConnectedReductive G) {K : Subgroup (InfiniteAdelicGroupPoints F G)}
    (hK : CompactIwasawa.IsMaximalCompact K) {f ψ : E → ℂ}
    (hf : Continuous f) (hInv : IsLeftInvariantUnder σ.range f) (hGrow : HasModerateGrowth rho π f)
    (hψ : IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range K rho ψ) (hc : IsCoverCuspidal π σ ψ)
    (b : E) : Integrable (pair f ψ b) μ := by
  let := borelSpace_coverNormOneRationalQuotient hπ hσ
  let := (coverNormOneQuotientMeasure_spec hπ hσ).2.2 hG
  obtain ⟨fam, lifts, S, hS, hrapid⟩ := coverAutomorphicCuspidalRapidDecay hπ hσ hsmooth hcalc rho hG hN
  have hDecay := hrapid K hK ψ hψ (hc.isCuspidalAlong_top hπ hσ fam lifts)
  obtain ⟨C, r, hC, hr, hBd⟩ := (coverModerateGrowth_iff_heightBound rho hN f).mp hGrow
  obtain ⟨B, _, hB⟩ := exists_bound_coverNormOnePairingIntegrand hπ hσ rho hN S hS hψ.1 hDecay
    (isCompact_singleton (x := b)) hr
  have hcont : Continuous (pair f ψ b) := by
    exact (continuous_coverNormOnePairingIntegrand hσ hf hψ.2.1.1 hInv hψ.1).comp
      (continuous_id.prodMk continuous_const)
  have hInt : Integrable (fun _ : Q => C * B) μ := integrable_const _
  exact hInt.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hB f hInv C hC.le hBd x b (Set.mem_singleton b))

/-- A cuspidal automorphic function on a covering is determined by its norm-one
pairings against cuspidal automorphic tests at all right translates. -/
def CoverCuspidalNormOneSeparationStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := ‹IsAffineHom G.X.hom›
  have := hN
  IsConnectedReductive G → ∀ K : Subgroup (InfiniteAdelicGroupPoints F G), CompactIwasawa.IsMaximalCompact K →
    ∀ f : E → ℂ, IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range K rho f →
      IsCoverCuspidal π σ f →
      (∀ ψ : E → ℂ, IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range K rho ψ →
        IsCoverCuspidal π σ ψ → ∀ b : E, (∫ x, pair f ψ b x ∂μ) = 0) →
      f = 0

theorem coverCuspidalNormOneSeparation : CoverCuspidalNormOneSeparationStatement hπ hσ rho hN hsmooth hcalc := by
  intro hG K hK f hf hc hZero
  funext x
  obtain ⟨m, b, hb, hx⟩ := exists_mul_central_coverNormOne hπ hG x
  let ψ : E → ℂ := fun y => f (y * b)
  have hψ := hf.rightTranslate_of_mem_center hπ rho hN hsmooth hcalc hG b hb
  have hcψ := hc.rightTranslate b
  have hInt := integrable_coverNormOnePairing_of_cuspidal hπ hσ rho hN hsmooth hcalc hG hK
    hf.2.1.1 hf.1 hf.2.2.2.2 hψ hcψ b
  have he : pair f ψ b = pair ψ ψ 1 := by
    funext y
    simp only [coverNormOnePairingIntegrand, mul_one, ψ]
  rw [he] at hInt
  have hZ : (∫ y, pair ψ ψ 1 y ∂μ) = 0 := by
    rw [← he]
    exact hZero ψ hψ hcψ b
  have hm := coverNormOnePairingDetection hπ hσ ψ hψ.2.1.1 hψ.1 hInt hZ m
  simpa only [ψ, hx, Pi.zero_apply] using hm

end Langlands.Covering.CentralCover
