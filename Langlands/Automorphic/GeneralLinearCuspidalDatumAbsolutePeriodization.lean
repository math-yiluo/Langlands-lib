import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketGram
import Langlands.Automorphic.GeneralLinearCuspidalDatumProfileCosetCount
import Langlands.Global.AdelicWeightedCompactSplitProfile

/-! # Square integrability of absolute compact-profile periodization -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  AdelicGroupPoints AdelicBlockEisensteinGeometry GeneralLinearGroupPoints
  GeneralLinearStandardFamily PositiveRealTorus RepresentationGrowth GroupSchemeFunctions
  LeftCosetSpace

variable {F : Type} [Field F] [NumberField F] {n k : ℕ} (d : Fin k → ℕ)
  (hd : ∑ j, (d j + 1) = n)

local notation "GLG" => groupScheme (Fin n) (CommRingCat.of F)
local notation "fam" => family F n
local notation "Bd" => cuspidalDatumShape d hd
local notation "J" => blockIndex F n (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "p" => StandardParabolicFamily.p (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "l" => StandardParabolicFamily.l (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "M" => StandardParabolicFamily.M (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "B" => relativePositiveSubgroup (l ≫ p) (StandardParabolicFamily.a (family F n)
  (blockIndex F n (cuspidalDatumShape d hd)))
local notation "K" => standardCompactPoints F n
local notation "A" => AdelicGroupPoints F GLG
local notation "A₁" => normOneSubgroup F GLG
local notation "Γ" => rationalNormOneSubgroup F GLG
local notation "Γ₀" => rationalSubgroup F GLG
local notation "Λ" => parabolicRationalNormOneSubgroup p
local notation "U" => SubgroupFunctor.range
  (StandardParabolicFamily.iU (family F n) (blockIndex F n (cuspidalDatumShape d hd)) ≫ p)
local notation "AU" => AdelicSubgroupPoints.adelicPoints F GLG U

private local instance absolutePeriodizationGLAffine : IsAffine (GLG).X.left :=
  isAffine_groupScheme (Fin n) _
private local instance absolutePeriodizationGLFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The summand of a compact-profile packet on the adelic group, before
periodization. -/
def cuspidalDatumProfileSection (φ : AdelicGL F n → ℂ) (h₀ : (Fin k → ℝ) → ℂ) (g : A) : ℂ :=
  h₀ (cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F n g))) *
    φ (adelicHomeomorph F n g)

/-- Square integrability of the periodization of the absolute value of
a compact-profile summand on the norm-one rational quotient. -/
def CuspidalDatumAbsolutePeriodizationSquareIntegrable
    (φ : AdelicGL F n → ℂ) (h₀ : (Fin k → ℝ) → ℂ) : Prop :=
  (∫⁻ q : NormOneRationalQuotient F GLG,
    nonnegativePeriodization Λ Γ (fun g : A₁ => ‖cuspidalDatumProfileSection d hd φ h₀ g.val‖ₑ)
      q.out ^ 2 ∂normOneRationalQuotientHaarMeasure F GLG) < ∞

variable [CompactSpace (AdeleQuotient F)] {S : ∀ j, CuspidalOperatorRealization F (d j)}
  {φ : AdelicGL F n → ℂ} {h₀ : (Fin k → ℝ) → ℂ}

set_option maxHeartbeats 3200000 in
/-- The absolute compact-profile packet of a cuspidal inducing section
has finite square integral on the norm-one rational quotient. -/
theorem cuspidalDatumAbsolutePeriodizationSquareIntegrable (hn : 0 < n)
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ)
    (hcusp : (fam).IsCuspidalAlong J (φ ∘ adelicHomeomorph F n))
    (hh₀ : ContDiff ℝ (⊤ : ℕ∞) h₀) (hcompact : HasCompactSupport h₀) :
    CuspidalDatumAbsolutePeriodizationSquareIntegrable d hd φ h₀ := by
  classical
  let hG := isConnectedReductive_generalLinear F (Fin n)
  let rho := MatrixRepresentation.standard (Fin n) (CommRingCat.of F)
  have hrho : IsClosedSubgroup rho := by
    change IsClosedImmersion (𝟙 (GLG).X.left)
    infer_instance
  let hK := isIwasawaCompact_p F n J
  let hK₀ := isIwasawaCompact_p F n (fam).bot
  let hKmax := standardCompactPoints_isMaximalCompact F n
  let ψ := φ ∘ adelicHomeomorph F n
  let f := cuspidalDatumProfileSection d hd φ h₀
  let H (g : A) := cuspidalDatumCentreProjection d
    (cuspidalDatumHeight d hd (adelicHomeomorph F n g))
  have hH (j : Fin k) (x : A) :
      H x j = realParameterPairing F P (relativeBlockParameter F Bd j) (hK.height x) :=
    cuspidalDatumCentreProjection_height d hd hK x j
  have hHc : Continuous H := by
    apply continuous_pi
    intro j
    simp only [hH]
    exact (InducedInnerProductIntegrable.continuous_realParameterPairing _).comp hK.continuous_height
  have hA := hφ.isAutomorphicOn hn hS hG.smoothDimension_spec
  have hf : Continuous f := (hh₀.continuous.comp hHc).mul hA.2.1.1
  have hfInv : IsLeftInvariantUnder F GLG (rationalImage F p) f := by
    intro r hr x
    have hψInv : ψ (r * x) = ψ x :=
      hA.1 r (rationalImage_le_parabolicQuotientSubgroup p ((fam).iU J) l
        ((fam).isCompatible J).levi ((fam).isUnipotentRadical J) hr) x
    have hHr : H (r * x) = H x := by
      obtain ⟨y, rfl⟩ := hr
      funext j
      exact (hH j _).trans ((congrArg (realParameterPairing F P (relativeBlockParameter F Bd j))
        (hK.height_rational_mul y x)).trans (hH j x).symm)
    change h₀ (H (r * x)) * ψ (r * x) = h₀ (H x) * ψ x
    rw [hHr, hψInv]
  have hfU (u : AU) (x : A) : f (u.val * x) = f x := by
    obtain ⟨y, hy⟩ := u.property
    change AdelicGroupPoints F ((fam).U J) at y
    change map F ((fam).U J) GLG ((fam).iU J ≫ p) y = u.val at hy
    have hψU : ψ (u.val * x) = ψ x :=
      hA.1 u.val (Subgroup.mem_sup_left ⟨y, hy⟩) x
    have hHU : H (u.val * x) = H x := by
      have hHeights : hK.height (u.val * x) = hK.height x := by
        rw [← hy, map_comp_apply_of_hom,
          hK.height_unipotent_mul ((fam).isUnipotentRadical J).1.isUnipotent]
      funext j
      exact (hH j _).trans ((congrArg (realParameterPairing F P (relativeBlockParameter F Bd j))
        hHeights).trans (hH j x).symm)
    change h₀ (H (u.val * x)) * ψ (u.val * x) = h₀ (H x) * ψ x
    rw [hHU, hψU]
  obtain ⟨band, D, e, hband, hD, he, hbandInv, hBand, hCount⟩ :=
    cuspidalDatumProfileCosetCount d hd rho hn hrho (tsupport h₀) hcompact
  let band₁ := (fun x : A₁ => x.val) ⁻¹' band
  let w := nonnegativePeriodization (rationalImage F p) Γ₀ (band.indicator fun _ => 1)
  have hBandFn (r : A) (hr : r ∈ rationalImage F p) (x : A) :
      band.indicator (fun _ => (1 : ℝ≥0∞)) (r * x) = band.indicator (fun _ => 1) x := by
    simp only [Set.indicator]
    rw [if_congr (hbandInv r hr x) rfl rfl]
  have hw : Measurable w := measurable_nonnegativePeriodization _ _
    (isDiscrete_rationalSubgroup F GLG) (measurable_const.indicator hband)
  have hwInv (r : A) (hr : r ∈ rationalImage F p) (x : A) : w (r * x) = w x :=
    nonnegativePeriodization_mul_left _ _ hBandFn ⟨r, rationalImage_le_rationalSubgroup p hr⟩ x
  have hCount₁ (x : A₁) :
      nonnegativePeriodization Λ Γ (band₁.indicator fun _ => 1) x = w x.val :=
    nonnegativePeriodization_parabolic_normOne p _ hBandFn x
  have hΛ (r : A₁) (hr : r ∈ Λ) : r.val ∈ rationalImage F p := by
    obtain ⟨_, ⟨y, rfl⟩, h⟩ := hr
    exact ⟨y, congrArg Subtype.val h⟩
  have hband₁ : MeasurableSet band₁ := hband.preimage measurable_subtype_coe
  have hband₁Inv (r : A₁) (hr : r ∈ Λ) (x : A₁) : r * x ∈ band₁ ↔ x ∈ band₁ :=
    hbandInv _ (hΛ r hr) _
  have hfsupp (x : A₁) (hx : x ∉ band₁) : f x.val = 0 := by
    have hz : h₀ (H x.val) = 0 := by
      by_contra hnz
      exact hx (hBand x (subset_closure hnz))
    change h₀ (H x.val) * ψ x.val = 0
    rw [hz, zero_mul]
  let rJ := (Fintype.equivFin ((fam).relativeSimpleRoots J)).symm
  obtain ⟨eJ, xJ, hRel, hDual, -⟩ := (fam).exists_relativeSplitHeightTransform J rJ
  obtain ⟨Φ, hΦi, hΦ⟩ := exists_cuspidalDatumCoordinates d hd hK rJ eJ xJ hRel hDual
  let profile : B → ℂ := cuspidalDatumMellinProfile Φ h₀ ∘ xJ
  obtain ⟨hprofile, hprofiles⟩ := cuspidalDatumMellinProfile_contDiff_hasCompactSupport hΦi
    hh₀ hcompact
  have hSlice (m : normOneSubgroup F M) (b : B) (k : K) :
      f (map F M GLG (l ≫ p) m.val * ((fam).relativeSplitPoint J b * k.val)) =
        ψ (map F M GLG (l ≫ p) m.val * ((fam).relativeSplitPoint J b * k.val)) * profile b := by
    let g := map F M GLG (l ≫ p) m.val * ((fam).relativeSplitPoint J b * k.val)
    change h₀ (H g) * ψ g = ψ g * h₀ (Φ (xJ b))
    rw [show H g = Φ (hK.mellinHeightCoordinates eJ g) from hΦ g]
    dsimp only [g]
    rw [(fam).mellinHeightCoordinates_relativeSplitSlice J hK eJ xJ hDual m b k, mul_comm]
  have hdecay := (fam).exists_uniformWeightedBound_of_cuspidalCompactSlices J hKmax
    (isMaximalCompactSubgroup_levi F n J) rho hn hG.smoothDimension_spec ψ hA
    (fun k => (fam).isLeviCuspForm_inducingCompactSlice J hKmax rho
      hG.smoothDimension_spec hrho hA hcusp k) e
  have hWeighted := (fam).weightedCompactSplitProfileSquareIntegral J hK₀ rho hn
    w hw hwInv hD he hCount f ψ profile (hprofile.continuous.comp xJ.continuous)
    (hprofiles.comp_homeomorph xJ) hf.measurable hfInv hfU
    (hφ.isSplitComponentEquivariant hn hS) hSlice hdecay
  let hΓ := isDiscrete_rationalNormOneSubgroup F GLG
  let hle := (fam).parabolicRationalNormOneSubgroup_le J
  have hSquare := periodizationSquareIntegralBound Λ Γ hle hΓ (Measure.haar : Measure A₁)
    hband₁ hband₁Inv (hf.measurable.comp measurable_subtype_coe)
    (fun r hr x => hfInv _ (hΛ r hr) _) hfsupp
    (fun x => ((hCount₁ x).le.trans (hCount x.val)).trans_lt ENNReal.ofReal_lt_top |>.ne)
  unfold PeriodizationSquareIntegralBound at hSquare
  simp_rw [hCount₁] at hSquare
  exact hSquare.trans_lt hWeighted

end Langlands.Automorphic.DiscreteHeckeIsolation
