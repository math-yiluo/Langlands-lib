import Langlands.Global.AdelicNormOneCuspidalDecay
import Langlands.Global.AdelicWeightedCompactSplitProfile

/-! # A band majorant for translated Levi coefficients -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  PositiveRealTorus RepresentationGrowth

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "P" => fam.P J
local notation "p" => fam.p J
local notation "l" => fam.l J
local notation "j" => (fam.l J ≫ fam.p J)
local notation "B" => relativePositiveSubgroup j (fam.a J)
local notation "rel" => fam.relativeSplitPoint J
local notation "inc" => map F M G j
local notation "U" => SubgroupFunctor.range (fam.iU J ≫ p)
local notation "AU" => AdelicSubgroupPoints.adelicPoints F G U
local notation "M₁" => normOneSubgroup F M
local notation "ΓM" => rationalNormOneSubgroup F M
local notation "H" => adelicHeight F G rho
local notation "HM" => adelicHeight F M (j ≫ rho)

private local instance : IsClosed (AU : Set A) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (fam.iU J ≫ p)

/-- Polynomially weighted squares of a rapidly decreasing Levi coefficient
remain bounded on a compact band, uniformly over compact norm-one Levi shifts. -/
def AdelicTranslatedLeviBandMajorantStatement : Prop :=
  0 < N → IsCompact (K : Set A) →
    ∀ (C : Set B) (D : Set M₁), IsCompact C → IsCompact D →
      ∀ (w : A → ℝ≥0∞) (c e : ℝ), 0 ≤ c → 0 ≤ e →
        (∀ r ∈ rationalImage F p, ∀ x, w (r * x) = w x) →
        (∀ x, w x ≤ ENNReal.ofReal (c * H x ^ e)) →
        ∀ ψ : AdelicGroupPoints F M → ℂ,
          IsLeftInvariantUnder F M (rationalSubgroup F M) ψ →
          HasRapidDecayOnNormOneRepresentatives (j ≫ rho) ψ →
          ∃ T : ℝ, 0 ≤ T ∧ ∀ (u : AU) (m₀ : M₁) (b : B) (k : K) (t : M₁),
            b ∈ C → t ∈ D →
            w (u.val * (inc m₀.val * (rel b * k.val))) * ‖ψ (m₀ * t).val‖ₑ ^ 2 ≤ ENNReal.ofReal T

theorem adelicTranslatedLeviBandMajorant :
    fam.AdelicTranslatedLeviBandMajorantStatement J (K := K) rho := by
  intro hN hK C D hC hD w c e hc he hWinv hW ψ hInv hDecay
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨U₀, hU₀, hRep⟩ := fam.exists_compactRadicalRepresentatives_after_Levi J
  have hpos (x : A) : 1 ≤ H x := one_le_adelicHeight F G rho hN x
  have hnonneg (x : A) : 0 ≤ H x := zero_le_one.trans (hpos x)
  have hHM (a : AdelicGroupPoints F M) : HM a = H (inc a) := by
    change adelicHeight F M (rho.restrict j) a = _
    simp only [adelicHeight, adelicMatrix_restrict]
  let s (b : B) (k : K) := rel b * k.val
  have hs : Continuous (fun z : B × K => s z.1 z.2) := by
    have hRel : Continuous rel := (inc).continuous.comp
      ((positivePointMap F M (fam.A J) (fam.a J)).continuous.comp continuous_subtype_val)
    exact (hRel.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hHeight := continuous_adelicHeight F G rho hN
  obtain ⟨uBound, huBound⟩ := (hU₀.image (hHeight.comp continuous_subtype_val)).bddAbove
  obtain ⟨sBound, hsBound⟩ := ((hC.prod isCompact_univ).image (hHeight.comp hs)).bddAbove
  obtain ⟨tBound, htBound⟩ :=
    (hD.image (hHeight.comp ((inc).continuous.comp continuous_subtype_val).inv)).bddAbove
  let L := max uBound 1 * max tBound 1 * max sBound 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨a, ha⟩ := exists_nat_ge e
  obtain ⟨E, hE, hDec⟩ := hDecay a
  refine ⟨c * L ^ e * E ^ 2, by positivity, ?_⟩
  intro u m₀ b k t hb ht
  obtain ⟨qR, hqR⟩ := hDec (m₀ * t)
  let m' := rationalNormOne F M qR * m₀
  have hm' : LeftCosetSpace.mk ΓM m' = LeftCosetSpace.mk ΓM m₀ :=
    LeftCosetSpace.mk_subgroup_mul ΓM ⟨rationalNormOne F M qR, ⟨qR, rfl⟩⟩ m₀
  obtain ⟨_, u', r, _, hu', hr, hq⟩ := hRep u m₀ m' hm'
  let x := u'.val * (inc m'.val * s b k)
  have hx : w x = w (u.val * (inc m₀.val * s b k)) := by
    dsimp only [x]
    rw [hq, hWinv r hr]
  have hψ : ψ (rational F M qR * (m₀ * t).val) = ψ (m₀ * t).val :=
    hInv _ ⟨qR, rfl⟩ _
  simp only [Subgroup.coe_mul, ← mul_assoc] at hqR
  change ‖ψ (m' * t).val‖ * HM (m' * t).val ^ a ≤ E at hqR
  have hψ' : ψ (m' * t).val = ψ (m₀ * t).val := by
    change ψ ((rational F M qR * m₀.val) * t.val) = _
    rw [mul_assoc]
    exact hψ
  have hu₀ : H u'.val ≤ max uBound 1 := (huBound ⟨u', hu', rfl⟩).trans (le_max_left _ _)
  have hs₀ : H (s b k) ≤ max sBound 1 :=
    (hsBound ⟨(b, k), ⟨hb, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
  have ht₀ : H (inc t.val)⁻¹ ≤ max tBound 1 :=
    (htBound ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hProd : inc m'.val = inc (m' * t).val * (inc t.val)⁻¹ := by
    simp only [Subgroup.coe_mul, map_mul, mul_inv_cancel_right]
  have hM₀ : H (inc m'.val) ≤ H (inc (m' * t).val) * max tBound 1 := by
    rw [hProd]
    exact (adelicHeight_mul_le F G rho hN (inc (m' * t).val) (inc t.val)⁻¹).trans
      (mul_le_mul_of_nonneg_left ht₀ (hnonneg _))
  have hX : H x ≤ L * H (inc (m' * t).val) := by
    calc
      _ ≤ H u'.val * (H (inc m'.val) * H (s b k)) :=
        (adelicHeight_mul_le F G rho hN _ _).trans
          (mul_le_mul_of_nonneg_left (adelicHeight_mul_le F G rho hN _ _) (hnonneg _))
      _ ≤ max uBound 1 * ((H (inc (m' * t).val) * max tBound 1) * max sBound 1) :=
        mul_le_mul hu₀ (mul_le_mul hM₀ hs₀ (hnonneg _)
          (mul_nonneg (hnonneg _) (zero_le_one.trans (le_max_right _ _))))
          (mul_nonneg (hnonneg _) (hnonneg _)) (zero_le_one.trans (le_max_right _ _))
      _ = _ := by dsimp only [L]; ring
  let h := H (inc (m' * t).val)
  let v := ‖ψ (m₀ * t).val‖
  have hv : 0 ≤ v := norm_nonneg _
  have hvBound : v * h ^ a ≤ E := by rwa [hψ', hHM] at hqR
  have hvE : v ≤ E := (le_mul_of_one_le_right hv (one_le_pow₀ (hpos _))).trans hvBound
  have hvH : v * h ^ e ≤ E := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hv) hvBound
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (hpos _) ha
  have hXe : H x ^ e ≤ L ^ e * h ^ e := by
    rw [← Real.mul_rpow hL (hnonneg _)]
    exact Real.rpow_le_rpow (hnonneg _) hX he
  rw [← hx]
  calc
    _ ≤ ENNReal.ofReal (c * H x ^ e) * ‖ψ (m₀ * t).val‖ₑ ^ 2 := mul_le_mul' (hW x) le_rfl
    _ = ENNReal.ofReal ((c * H x ^ e) * v ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow hv,
        ENNReal.ofReal_mul (mul_nonneg hc (Real.rpow_nonneg (hnonneg _) _))]
    _ ≤ ENNReal.ofReal (c * L ^ e * E ^ 2) := ENNReal.ofReal_le_ofReal (calc
      _ ≤ (c * (L ^ e * h ^ e)) * v ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXe hc) (sq_nonneg _)
      _ = (c * L ^ e) * ((v * h ^ e) * v) := by ring
      _ ≤ _ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hvH hvE hv hE)
          (mul_nonneg hc (Real.rpow_nonneg hL _)))

end Langlands.Global.StandardParabolicFamily
