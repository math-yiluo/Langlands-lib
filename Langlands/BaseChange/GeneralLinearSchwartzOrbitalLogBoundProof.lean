import Langlands.BaseChange.GeneralLinearBlockConstantTerm
import Langlands.BaseChange.GeneralLinearConjugationInduction
import Langlands.BaseChange.GeneralLinearSchwartzOrbitalLogBoundStatement

/-!
# Discriminant-normalized orbital integrals of `Ξ` on `GL_n(F)` with a logarithmic loss

`generalLinearSchwartzOrbitalLogBound` proves `GeneralLinearSchwartzOrbitalLogBoundStatement`.
`generalLinearSchwartzOrbitalLogBound_of_twoBlockConstantTerm` derives it from the constant-term
estimate on two-block Levis (`GLTwoBlockConstantTerm`), through the conjugation-integral bounds
`glConjugationBound` and the section estimate `WeylTorus.exists_orbital_le_conjugation_lintegral`;
`glTwoBlockConstantTerm` proves that estimate from `GeneralLinear.exists_blockConstantTerm_le`.
The bound holds for every regular point of the torus. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal ValuativeRel

namespace Langlands.BaseChange

open Aubert.General.RationalPointFamily GroupScheme HarishChandraSchwartz QuotientIntegration
open JacquetLanglands

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] glMeasurableSpace glBorelSpace
attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

universe u

/-- `x^(-e) y^(-e) ≤ 2^e z^(-e)` when `z ≤ 2 x y`. -/
private theorem rpow_neg_mul_rpow_neg_le {x y z e : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : 0 ≤ e) (h : z ≤ 2 * (x * y)) : x ^ (-e) * y ^ (-e) ≤ 2 ^ e * z ^ (-e) := by
  rw [← Real.mul_rpow hx.le hy.le]
  have h2 : z / 2 ≤ x * y := by linarith
  have h3 := Real.rpow_le_rpow_of_nonpos (by positivity) h2 (neg_nonpos.mpr he)
  rwa [Real.div_rpow hz.le zero_le_two, Real.rpow_neg zero_le_two, div_eq_mul_inv,
    inv_inv, mul_comm (z ^ (-e))] at h3

open Langlands.ProductLeviChamber (twoBlock) in
/-- **The two-block constant-term estimate.** The constant-term estimate for block parabolics
`GeneralLinear.exists_blockConstantTerm_le` (arbitrary block shape, arbitrary Haar measure on the
unipotent radical, arbitrary decay on the Levi) specializes to `GLTwoBlockConstantTerm`: two
blocks, the Haar measure `orbitalDescentRadicalHaar`, decay exponent `0` on the Levi, and the
exponent on `G` enlarged to a nonnegative one. -/
theorem glTwoBlockConstantTerm (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : GLTwoBlockConstantTerm F := by
  intro n k hk hkn
  obtain ⟨d', c, hc, hb⟩ := GeneralLinear.exists_blockConstantTerm_le (F := F)
    (Nat.lt_trans hk hkn) (twoBlock n k hk hkn) (isCompact_glIntegralPoints F)
    (isIwasawaPair_glIntegralPoints F)
    (orbitalDescentRadicalHaar (E := F) (twoBlock n k hk hkn)) 0
  refine ⟨max d' 0, c, le_max_right _ _, hc, fun x => ?_⟩
  refine le_trans ?_ ((hb x).trans_eq ?_)
  · refine mul_le_mul' le_rfl (lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ (glXi_nonneg (F := F) _)
    have h1 : 1 ≤ 1 + matrixHeight F n
        ((twoBlock n k hk hkn).leviEmbedding F x * (u : GeneralLinear n F)) := by
      linarith [matrixHeight_nonneg (F := F)
        ((twoBlock n k hk hkn).leviEmbedding F x * (u : GeneralLinear n F))]
    exact Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg (le_max_left _ _))
  · rw [neg_zero, Real.rpow_zero, mul_one]
    congr 2
    exact Fin.prod_univ_two (fun i => glXi F ((twoBlock n k hk hkn).size i) (x i))

/-- **The logarithmic-loss orbital bound from the two-block constant-term estimate.** For every
rational maximal torus `T` of `GL_n(F)`, the conjugation-integral bound
`J_d(t) ≤ C (1 + σ(t))^e / √|D(t)|` of `glConjugationBound` and the section estimate
`WeylTorus.exists_orbital_le_conjugation_lintegral` (applied to `Ξ (1 + σ)^(-e)`) give
`√|D(t)| ∫_{T\G} Ξ(g⁻¹ t g) (1 + σ(g⁻¹ t g))^(-r) dg ≤ C' (1 + |log |D(t)||)^N` for every regular
`t ∈ T`, without restriction to the determinant window. -/
theorem generalLinearSchwartzOrbitalLogBound_of_twoBlockConstantTerm
    (hCT : ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F], GLTwoBlockConstantTerm F) :
    GeneralLinearSchwartzOrbitalLogBoundStatement.{u} := by
  intro F _ _ _ _ _ n hn X K i ν₀ e hK hI mG bG μG hμG T μT hT₁ hT₂ ν hcompat
  obtain rfl : mG = borel _ := bG.measurable_eq
  have : Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
    (isConnectedReductive_generalLinear F (Fin n)).smooth
  obtain ⟨d, C₁, e', hd, hC₁, he', hJ⟩ := glConjugationBound (hCT F) n hn T
  obtain ⟨c, A, hc, hA, hsec⟩ := T.exists_orbital_le_conjugation_lintegral hn μG μT ν hcompat
  -- the Haar measure is a multiple of the normalized one
  set κ := μG (TwistedVanDijk.integralGL F n) with hκdef
  have hκ : κ ≠ ⊤ := (TwistedVanDijk.isCompact_integralGL (E := F) n).measure_lt_top.ne
  have hμ : μG = κ • glHaar F n := by
    have h := Measure.haarMeasure_unique μG (TopologicalSpace.PositiveCompacts.mk
      ⟨(TwistedVanDijk.integralGL F n : Set (GeneralLinear n F)),
        TwistedVanDijk.isCompact_integralGL n⟩
      (by
        rw [(TwistedVanDijk.isOpen_integralGL (E := F) n).interior_eq]
        exact ⟨1, (TwistedVanDijk.integralGL F n).one_mem⟩))
    exact h
  have hσc := continuous_matrixHeight_of_pos (F := F) hn
  have hpos (y : GeneralLinear n F) : 0 < 1 + matrixHeight F n y := by
    have := matrixHeight_nonneg (F := F) y
    positivity
  let f : GeneralLinear n F → ℝ := fun z => glXi F n z * (1 + matrixHeight F n z) ^ (-e')
  have hfc : Continuous f := continuous_glXi.mul
    ((continuous_const.add hσc).rpow_const fun y => Or.inl (hpos y).ne')
  have hf0 (z : GeneralLinear n F) : 0 ≤ f z :=
    mul_nonneg (glXi_nonneg z) (Real.rpow_nonneg (hpos z).le _)
  refine ⟨d + 2 * e', (c * κ).toReal * (1 + A) ^ (d + e') * 2 ^ e' * C₁, ⌈d + e'⌉₊,
    by positivity, by positivity, fun t _ => ?_⟩
  have hD : weylDiscriminant t.val.val ≠ 0 := T.weylDiscriminant_ne_zero t
  set w : ℝ := (T.discriminantWeight t : ℝ) with hwdef
  set L : ℝ := |Real.log w| with hLdef
  have hw : 0 < w := T.discriminantWeight_pos t hD
  have hw' : LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant t.val.val) = w := rfl
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  set σt := matrixHeight F n t.val.val
  -- the section estimate applied to `f = Ξ (1 + σ)^(-e')` with exponent `d + e'`
  have hsec' := hsec t (d + e') (by positivity) f hfc.measurable hf0
  have hlhs : ∫⁻ q, ENNReal.ofReal
      (rationalXi hK hI (e.symm (T.ordinaryOrbitMap (q, t))) *
        (1 + matrixHeight F n (T.ordinaryOrbitMap (q, t))) ^ (-(d + 2 * e'))) ∂ν =
      ∫⁻ q, ENNReal.ofReal (f (T.ordinaryOrbitMap (q, t)) *
        (1 + matrixHeight F n (T.ordinaryOrbitMap (q, t))) ^ (-(d + e'))) ∂ν := by
    refine lintegral_congr fun q => ?_
    simp only [f]
    rw [mul_assoc, ← Real.rpow_add (hpos _), show -e' + -(d + e') = -(d + 2 * e') by ring]
    rfl
  -- the conjugation integral of `f`
  have hint : ∫⁻ y, ENNReal.ofReal (f (y⁻¹ * t.val.val * y) *
        (1 + matrixHeight F n y) ^ (-(d + e'))) ∂μG ≤
      ENNReal.ofReal (2 ^ e' * (1 + σt) ^ (-e')) * (κ * glConjIntegral F n d t.val.val) := by
    rw [hμ, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, mul_comm _ κ, mul_assoc,
      glConjIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr with y
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (Real.rpow_nonneg (hpos _).le _))]
    apply ENNReal.ofReal_le_ofReal
    simp only [f]
    have hw0 := glXi_nonneg (y⁻¹ * t.val.val * y)
    have hconj := matrixHeight_conj_le y t.val.val
    have hcomp : 1 + matrixHeight F n t.val.val ≤
        2 * ((1 + matrixHeight F n (y⁻¹ * t.val.val * y)) * (1 + matrixHeight F n y)) := by
      have h1 : matrixHeight F n t.val.val ≤
          2 * matrixHeight F n y + matrixHeight F n (y⁻¹ * t.val.val * y) := by
        have := matrixHeight_conj_le y⁻¹ (y⁻¹ * t.val.val * y)
        rwa [inv_inv, show y * (y⁻¹ * t.val.val * y) * y⁻¹ = t.val.val by group,
          show matrixHeight F n y⁻¹ = matrixHeight F n y by
            rw [matrixHeight, matrixHeight, inv_inv, max_comm]] at this
      nlinarith [matrixHeight_nonneg (F := F) y,
        matrixHeight_nonneg (F := F) (y⁻¹ * t.val.val * y)]
    have hkey := rpow_neg_mul_rpow_neg_le (hpos (y⁻¹ * t.val.val * y)) (hpos y) (hpos _) he' hcomp
    have hsplit : (1 + matrixHeight F n y) ^ (-(d + e')) =
        (1 + matrixHeight F n y) ^ (-e') * (1 + matrixHeight F n y) ^ (-d) := by
      rw [← Real.rpow_add (hpos y)]
      congr 1
      ring
    rw [hsplit]
    calc glXi F n (y⁻¹ * t.val.val * y) * (1 + matrixHeight F n (y⁻¹ * t.val.val * y)) ^ (-e') *
          ((1 + matrixHeight F n y) ^ (-e') * (1 + matrixHeight F n y) ^ (-d))
        = ((1 + matrixHeight F n (y⁻¹ * t.val.val * y)) ^ (-e') *
            (1 + matrixHeight F n y) ^ (-e')) *
          (glXi F n (y⁻¹ * t.val.val * y) * (1 + matrixHeight F n y) ^ (-d)) := by ring
      _ ≤ (2 ^ e' * (1 + σt) ^ (-e')) *
          (glXi F n (y⁻¹ * t.val.val * y) * (1 + matrixHeight F n y) ^ (-d)) :=
        mul_le_mul_of_nonneg_right hkey
          (mul_nonneg hw0 (Real.rpow_nonneg (hpos _).le _))
  have hJt := hJ t.val.val t.val.property t.property
  rw [hw'] at hJt
  have hcr : c * κ = ENNReal.ofReal (c * κ).toReal :=
    (ENNReal.ofReal_toReal (ENNReal.mul_ne_top hc hκ)).symm
  have hA1 : 0 ≤ 1 + A := by linarith
  have hL1 : 1 ≤ 1 + L := by linarith [abs_nonneg (Real.log w)]
  have hN : (1 + L) ^ (d + e') ≤ (1 + L) ^ (⌈d + e'⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil _)
  have hpow : ((1 + A) * (1 + L)) ^ (d + e') = (1 + A) ^ (d + e') * (1 + L) ^ (d + e') :=
    Real.mul_rpow hA1 (by linarith)
  have hσt := hpos t.val.val
  have hcancel : (1 + σt) ^ (-e') * (1 + σt) ^ e' = 1 := by
    rw [← Real.rpow_add hσt, neg_add_cancel, Real.rpow_zero]
  rw [hlhs]
  calc ENNReal.ofReal (Real.sqrt w) * ∫⁻ q, ENNReal.ofReal (f (T.ordinaryOrbitMap (q, t)) *
          (1 + matrixHeight F n (T.ordinaryOrbitMap (q, t))) ^ (-(d + e'))) ∂ν
      ≤ ENNReal.ofReal (Real.sqrt w) * (c * ENNReal.ofReal (((1 + A) * (1 + L)) ^ (d + e')) *
          (ENNReal.ofReal (2 ^ e' * (1 + σt) ^ (-e')) * (κ * ENNReal.ofReal
            (C₁ * (1 + σt) ^ e' / Real.sqrt w)))) := by
        gcongr
        refine hsec'.trans ?_
        gcongr
        exact hint.trans (by gcongr)
    _ = ENNReal.ofReal ((c * κ).toReal * (1 + A) ^ (d + e') * 2 ^ e' * C₁ *
          (1 + L) ^ (d + e')) := by
        rw [show ENNReal.ofReal (Real.sqrt w) * (c * ENNReal.ofReal (((1 + A) * (1 + L)) ^ (d + e')) *
            (ENNReal.ofReal (2 ^ e' * (1 + σt) ^ (-e')) * (κ * ENNReal.ofReal
              (C₁ * (1 + σt) ^ e' / Real.sqrt w)))) =
            (c * κ) * (ENNReal.ofReal (Real.sqrt w) *
              ENNReal.ofReal (((1 + A) * (1 + L)) ^ (d + e')) *
              ENNReal.ofReal (2 ^ e' * (1 + σt) ^ (-e')) *
              ENNReal.ofReal (C₁ * (1 + σt) ^ e' / Real.sqrt w)) by ring,
          hcr, ← ENNReal.ofReal_mul hsw.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hpow, div_eq_mul_inv, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        have h2 : Real.sqrt w * (Real.sqrt w)⁻¹ = 1 := mul_inv_cancel₀ hsw.ne'
        linear_combination ((c * κ).toReal * (1 + A) ^ (d + e') * (1 + L) ^ (d + e') * 2 ^ e' *
            C₁ * Real.sqrt w * (Real.sqrt w)⁻¹) * hcancel +
          ((c * κ).toReal * (1 + A) ^ (d + e') * (1 + L) ^ (d + e') * 2 ^ e' * C₁) * h2
    _ ≤ ENNReal.ofReal ((c * κ).toReal * (1 + A) ^ (d + e') * 2 ^ e' * C₁ *
          (1 + L) ^ (⌈d + e'⌉₊)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left hN (by positivity)

/-- **The discriminant-normalized orbital bound for `Ξ` on `GL_n(F)` with a logarithmic loss.**
For every rational maximal torus `T` of `GL_n(F)` there are `r`, `C ≥ 0` and `N` with
`√|D(t)| ∫_{T\G} Ξ(g⁻¹ t g) (1 + σ(g⁻¹ t g))^(-r) dg ≤ C (1 + |log |D(t)||)^N` for every regular
`t ∈ T`. -/
theorem generalLinearSchwartzOrbitalLogBound :
    GeneralLinearSchwartzOrbitalLogBoundStatement.{u} :=
  generalLinearSchwartzOrbitalLogBound_of_twoBlockConstantTerm fun F _ _ _ _ =>
    glTwoBlockConstantTerm F

end Langlands.BaseChange
