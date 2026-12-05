import Langlands.Global.AdelicCompactSplitProfileIntegrability
import Langlands.Global.AdelicParabolicQuotientSiegelBound

/-! # Weighted square integrability of compact split profiles -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus ParabolicIwasawaMeasure
  Automorphic.GroupSchemeFunctions RepresentationGrowth

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "P" => fam.P J
local notation "p" => fam.p J
local notation "l" => fam.l J
local notation "a" => fam.a J
local notation "B" => relativePositiveSubgroup (l ≫ p) a
local notation "rel" => fam.relativeSplitPoint J
local notation "relP" => fam.relativeParabolicSplitPoint J
local notation "leviMap" => map F M G (l ≫ p)
local notation "U" => SubgroupFunctor.range (fam.iU J ≫ p)
local notation "AU" => AdelicSubgroupPoints.adelicPoints F G U
local notation "M₁" => normOneSubgroup F M
local notation "ΓP" => parabolicRationalNormOneSubgroup p
local notation "ΓM" => rationalNormOneSubgroup F M
local notation "νP" => LeftCosetSpace.haarQuotientMeasure ΓP
  (isDiscrete_parabolicRationalNormOneSubgroup p)
local notation "νM" => Measure.restrict (Measure.haar : Measure M₁)
  (LeftCosetSpace.fundamentalDomain ΓM (isDiscrete_rationalNormOneSubgroup F M))
local notation "density" => relativePositiveDensity p l a

private local instance : IsClosed (AU : Set A) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (fam.iU J ≫ p)

/-- Finiteness of the weighted square integral on the norm-one parabolic quotient. -/
def WeightedCompactSplitProfileSquareIntegral (f : A → ℂ) (w : A → ℝ≥0∞) : Prop :=
  (∫⁻ q : LeftCosetSpace ΓP, w q.out.val * ‖f q.out.val‖ₑ ^ 2 ∂νP) < ∞

set_option maxHeartbeats 3200000 in
/-- A compact split profile of a section with uniformly decaying Levi slices
has finite square integral against a rational parabolic invariant weight of
polynomial height growth. -/
theorem weightedCompactSplitProfileSquareIntegral
    (hK : IsIwasawaCompact (fam.p fam.bot) K)
    {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
    (w : A → ℝ≥0∞) (hw : Measurable w)
    (hwInv : ∀ r ∈ rationalImage F p, ∀ g, w (r * g) = w g)
    {C e : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e)
    (hwBound : ∀ g, w g ≤ ENNReal.ofReal (C * adelicHeight F G rho g ^ e))
    (f ψ : A → ℂ) (profile : B → ℂ) (hp : Continuous profile)
    (hS : HasCompactSupport profile) (hf : Measurable f)
    (hfInv : IsLeftInvariantUnder F G (rationalImage F p) f)
    (hfU : ∀ u : AU, ∀ g, f (u.val * g) = f g) (hψ : IsSplitComponentEquivariant p l ψ)
    (hSlice : ∀ (m : M₁) (b : B) (k : K),
      f (leviMap m.val * (rel b * k.val)) = ψ (leviMap m.val * (rel b * k.val)) * profile b)
    (hdecay : fam.HasUniformCompactSliceBound J K rho ψ e) :
    fam.WeightedCompactSplitProfileSquareIntegral J f w := by
  classical
  have : T2Space B := (fam.relativeSplitCoordinatesEquiv J).isEmbedding.t2Space
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : IsFiniteMeasure νM := (fam.finiteMeasure_radicalLeviFundamentalDomains J).2
  let := fam.isProbabilityMeasure_restrict_fundamentalDomain J
  let := compactHaarProbability_isProbabilityMeasure F G K hK.isCompact
  obtain ⟨D, hD, hdecay⟩ := hdecay
  obtain ⟨U₀, hU₀, hRep⟩ := fam.exists_compactRadicalRepresentatives_after_Levi J
  let H := adelicHeight F G rho
  have hH := continuous_adelicHeight F G rho hN
  have hH₁ (g : A) : 1 ≤ H g := one_le_adelicHeight F G rho hN g
  have hH₀ (g : A) : 0 ≤ H g := zero_le_one.trans (hH₁ g)
  let S := tsupport profile
  let g (b : B) (k : K) := rel b * k.val
  have hRel : Continuous rel := (leviMap).continuous.comp
    ((positivePointMap F M (fam.A J) a).continuous.comp continuous_subtype_val)
  have hg : Continuous fun z : B × K => g z.1 z.2 :=
    (hRel.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  obtain ⟨A₀, hA₀⟩ := (hU₀.image (hH.comp continuous_subtype_val)).bddAbove
  obtain ⟨B₀, hB₀⟩ := ((hS.prod isCompact_univ).image (hH.comp hg)).bddAbove
  let R := max A₀ 1 * max B₀ 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let weight (b : B) := fam.halfModulus J (relP b) * profile b
  have hRelP : Continuous relP := (map F M P l).continuous.comp
    ((positivePointMap F M (fam.A J) a).continuous.comp continuous_subtype_val)
  have hweight : Continuous weight :=
    ((InducedInnerProductIntegrable.continuous_parameterPower
      (halfModulusParameter F P)).comp hRelP).mul hp
  obtain ⟨B₁, hB₁⟩ := (hS.image hweight.norm).bddAbove
  let E := max B₁ 0
  have hE : 0 ≤ E := le_max_right _ _
  let bound := ENNReal.ofReal ((C * R ^ e) * E ^ 2 * D ^ 2)
  let L (x : A) := w x * ‖f x‖ₑ ^ 2
  have hLm : Measurable L := hw.mul (hf.enorm.pow_const 2)
  have hLInv (r : A) (hr : r ∈ rationalImage F p) (x : A) : L (r * x) = L x := by
    dsimp only [L]
    rw [hwInv r hr, hfInv r hr]
  have hPoint (b : B) (m : M₁) (u : AU) (k : K) :
      L (u.val * (rel b * leviMap m.val) * k.val) ≤ S.indicator (fun _ => bound) b := by
    have hcomm : Commute (rel b) (leviMap m.val) := by
      unfold relativeSplitPoint
      exact (positivePointMap_commute F M (fam.A J) a
        (fam.isCompatible J).splitComponent.1.2 b.val m.val).map (leviMap)
    rw [hcomm.eq, mul_assoc u.val, mul_assoc (leviMap m.val)]
    by_cases hb : b ∈ S
    · rw [indicator_of_mem hb]
      obtain ⟨m', hm', hmD⟩ := hdecay (LeftCosetSpace.mk ΓM m)
      obtain ⟨_, u', r, _, hu', hr, hq⟩ := hRep u m m' hm'
      let x := u'.val * (leviMap m'.val * g b k)
      have hx : L x = L (u.val * (leviMap m.val * g b k)) := by
        dsimp only [x]
        rw [hq, hLInv _ hr]
      change L (u.val * (leviMap m.val * g b k)) ≤ bound
      rw [← hx]
      have hnorm : ‖f x‖ ≤ ‖ψ (leviMap m'.val * k.val)‖ * E := by
        calc
          _ = ‖ψ (leviMap m'.val * k.val)‖ * ‖weight b‖ := by
            dsimp only [x, g]
            rw [hfU, hSlice, fam.splitComponentEquivariant_relativeLeviSlice J hψ]
            simp only [weight, norm_mul]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ((hB₁ ⟨b, hb, rfl⟩).trans (le_max_left _ _))
            (norm_nonneg _)
      have hHu : H u'.val ≤ max A₀ 1 := (hA₀ ⟨u', hu', rfl⟩).trans (le_max_left _ _)
      have hHg : H (g b k) ≤ max B₀ 1 :=
        (hB₀ ⟨(b, k), ⟨hb, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
      have hHx : H x ≤ R * H (leviMap m'.val) := by
        calc
          _ ≤ H u'.val * (H (leviMap m'.val) * H (g b k)) :=
            (adelicHeight_mul_le F G rho hN _ _).trans
              (mul_le_mul_of_nonneg_left (adelicHeight_mul_le F G rho hN _ _) (hH₀ _))
          _ ≤ max A₀ 1 * (H (leviMap m'.val) * max B₀ 1) :=
            mul_le_mul hHu (mul_le_mul_of_nonneg_left hHg (hH₀ _))
              (mul_nonneg (hH₀ _) (hH₀ _)) (zero_le_one.trans (le_max_right _ _))
          _ = _ := by dsimp [R]; ring
      have hpow : H x ^ e ≤ R ^ e * H (leviMap m'.val) ^ e := by
        rw [← Real.mul_rpow hR (hH₀ _)]
        exact Real.rpow_le_rpow (hH₀ _) hHx he
      let v := ‖ψ (leviMap m'.val * k.val)‖
      let t := H (leviMap m'.val) ^ e
      have hv : 0 ≤ v := norm_nonneg _
      have hvt : v * t ≤ D := hmD k
      have hvD : v ≤ D :=
        (le_mul_of_one_le_right hv (Real.one_le_rpow (hH₁ _) he)).trans hvt
      have hCpos : 0 ≤ C * H x ^ e := mul_nonneg hC (Real.rpow_nonneg (hH₀ _) _)
      calc
        L x ≤ ENNReal.ofReal (C * H x ^ e) * ‖f x‖ₑ ^ 2 :=
          mul_le_mul' (hwBound x) le_rfl
        _ = ENNReal.ofReal ((C * H x ^ e) * ‖f x‖ ^ 2) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_mul hCpos]
        _ ≤ bound := ENNReal.ofReal_le_ofReal (calc
          _ ≤ (C * (R ^ e * t)) * (v * E) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow hC)
              (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)
              (mul_nonneg hC (mul_nonneg (Real.rpow_nonneg hR _) (Real.rpow_nonneg (hH₀ _) _)))
          _ = ((C * R ^ e) * E ^ 2) * ((v * t) * v) := by ring
          _ ≤ ((C * R ^ e) * E ^ 2) * (D * D) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hvt hvD hv hD)
              (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hR _)) (sq_nonneg _))
          _ = _ := by ring)
    · have hzero : profile b = 0 := by
        by_contra hn
        exact hb (subset_closure hn)
      rw [indicator_of_notMem hb]
      change L (u.val * (leviMap m.val * g b k)) ≤ 0
      dsimp only [L, g]
      rw [hfU, hSlice, hzero, mul_zero, enorm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  obtain ⟨da, hda, _, hcoord⟩ := fam.exists_lintegral_parabolicQuotient_eq J hK
  let : da.IsHaarMeasure := hda
  change (∫⁻ q : LeftCosetSpace ΓP, L q.out.val ∂νP) < ∞
  rw [hcoord L hLm hLInv]
  let boundM := bound * νM univ
  have hRad (b : B) (m : M₁) :
      fam.radicalCompactIntegral J hK L (rel b * leviMap m.val) ≤
        S.indicator (fun _ => bound) b := by
    unfold radicalCompactIntegral
    calc
      _ ≤ ∫⁻ k : K, ∫⁻ u : AU in LeftCosetSpace.fundamentalDomain
          (AdelicSubgroupPoints.rationalSubgroup F G U)
          (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G U),
          S.indicator (fun _ => bound) b ∂AdelicSubgroupPoints.normalizedHaarMeasure F G U
          ∂compactHaarProbability F G K hK.isCompact :=
        lintegral_mono fun k => lintegral_mono fun u => hPoint b m u k
      _ = _ := by rw [lintegral_const, measure_univ, mul_one, lintegral_const, measure_univ, mul_one]
  have hLevi (b : B) :
      (∫⁻ m : M₁, fam.radicalCompactIntegral J hK L (rel b * leviMap m.val) ∂νM) ≤
        S.indicator (fun _ => boundM) b := by
    calc
      _ ≤ ∫⁻ _ : M₁, S.indicator (fun _ => bound) b ∂νM := lintegral_mono (hRad b)
      _ = _ := by by_cases hb : b ∈ S <;> simp [lintegral_const, hb, boundM]
  have hδ : Measurable density :=
    ENNReal.measurable_ofReal.comp ((continuous_inverseModulus l).measurable.comp
      ((positivePointMap F M (fam.A J) a).continuous.measurable.comp measurable_subtype_coe))
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  calc
    _ ≤ ∫⁻ b, density b * S.indicator (fun _ => boundM) b ∂da :=
      lintegral_mono fun b => mul_le_mul' le_rfl (hLevi b)
    _ = (∫⁻ b, S.indicator (fun _ => boundM) b ∂da.withDensity density) :=
      (lintegral_withDensity_eq_lintegral_mul da hδ (measurable_const.indicator hSm)).symm
    _ = boundM * (da.withDensity density) S := lintegral_indicator_const hSm boundM
    _ < ∞ := ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top νM univ))
      (fam.relativePositiveDensity_measure_lt_top J da hS)

end Langlands.Global.StandardParabolicFamily
