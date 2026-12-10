import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedBruhat
import Langlands.Covering.KazhdanPatterson.KPSphericalShellAveraging
import Langlands.Covering.KazhdanPatterson.KPSimpleCorootPowerCovariance
import Langlands.Covering.KazhdanPatterson.KPTameFiniteSphericalIntegral
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.KPFiniteUnitBallEulerTail

/-! # The simple spherical factor in a tame adelic slice

See `KPSimpleTameSphericalSlice.md`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open _root_.MeasureTheory NumberField IsDedekindDomain Langlands.Global KTheory ValuativeRel
open GlobalClassFieldTheory.Reciprocity CompletionPadic HeckeEulerProduct
open Langlands.Covering.GenuineAutomorphic PrimitiveAdelicHeight
open GeneralLinear.PositiveSpherical (residueUnit residueUnit_val)
open LocalFactor.PadicAbelian (spectralVariable)
open NormalizedTwoCocycle.Extension (inl)
open scoped NNReal Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (v : Langlands.Global.FinitePlace K)

local notation "V" => KTheory.NumberFieldPlace K
local notation "q" => (Sum.inl v : KTheory.NumberFieldPlace K)
local notation "F" => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D₀)
local notation "I" => kpPlaceIdeleInclusion q
local notation "W" => kpSimpleCorootWeight (K := K) (n := n)
local notation "H" => kpNumberFieldPlacePairing hζ q
local notation "N" => (Ideal.absNorm v.asIdeal : ℝ)

omit [NumberField K] [NeZero n] in
private theorem coeff_pow (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

set_option maxHeartbeats 600000 in
private theorem placePairing_unit_iff (hv : q ∈ kpNumberFieldTamePlaces n)
    (a : Fˣ) (k : ℤ) (ha : FML.ord F a = (k : WithTop ℤ)) :
    (∀ b ∈ FML.unitGroup F, H a b = 1) ↔ (n : ℤ) ∣ k := by
  have hres : (n : 𝓀[F]) ≠ 0 := natCast_residue_finitePlaceCompletion_ne_zero v hv
  let H₀ : Fˣ →* Fˣ →* rootsOfUnity n F :=
    @KTheory.hilbertNormResiduePairing F _ (finitePlaceLocalArtinCompletionValuativeRel v)
      _ (finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v) n _
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
  have hpair : kpFinitePlaceHilbertPairing hζ v = H₀⁻¹ := by
    unfold kpFinitePlaceHilbertPairing kpFinitePlaceArithmeticPairing H₀
    with_reducible_and_instances rfl
  rw [← @hilbert_forall_unitGroup_eq_one_iff F _
    (finitePlaceLocalArtinCompletionValuativeRel v) _ (finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v)
    n _ (primitiveRoots_finitePlaceCompletion_nonempty hζ v) _ (Or.inr hpair) hres a k ha]
  simp only [kpNumberFieldPlacePairing_finite, ← (kpFinitePlaceCoefficientEquiv hζ v).map_one,
    MulEquiv.apply_eq_iff_eq]

private theorem unitGroup_of_order_zero (a : Fˣ) (ha : FML.ord F a = 0) : a ∈ FML.unitGroup F := by
  apply (Valuation.mem_unitGroup_iff F (valuation F) a).mpr
  have h : FML.ord F a = FML.ord F 1 := by rw [ha, FML.ord_one]
  rw [← (valuation F).map_one]
  exact le_antisymm
    ((Valuation.Compatible.vle_iff_le (a : F) 1).mp ((FML.ord_le_ord_iff F 1 a).mp h.ge))
    ((Valuation.Compatible.vle_iff_le (1 : F) a).mp ((FML.ord_le_ord_iff F a 1).mp h.le))

private theorem mem_integralRings_iff_order_nonneg (x : F) :
    x ∈ kpNumberFieldIntegralRings q ↔ 0 ≤ FML.ord F x := by
  rw [mem_kpNumberFieldIntegralRings_iff_norm, ← FML.ord_one F, FML.ord_le_ord_iff,
    finitePlaceCompletion_vle_iff v, norm_one]

private theorem order_pow_uniformizer (k : ℕ) :
    FML.ord F ((kpFiniteUniformizer v : F) ^ k) = ((k : ℤ) : WithTop ℤ) := by
  rw [(FML.ord F).map_pow, kpFiniteUniformizer_ord, nsmul_one]
  norm_cast

private theorem residue_eq : LocalField.residueCardinality F = Ideal.absNorm v.asIdeal := by
  rw [LocalField.residueCardinality, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact finitePlaceCompletion_residueField_card v

private theorem spectralVariable_norm_lt_one {z : ℂ} (hz : 0 < z.re) :
    ‖spectralVariable (topologicalData v) z‖ < 1 := by
  rw [norm_spectralVariable]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
    (neg_neg_of_pos hz)

private theorem spectralVariable_succ (z : ℂ) :
    spectralVariable (topologicalData v) (z + 1) = ((N : ℂ)⁻¹) * spectralVariable (topologicalData v) z := by
  have hN : 0 < N := by exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  unfold spectralVariable
  rw [residueCardinality_eq, neg_add, add_mul, Complex.exp_add, neg_one_mul, Complex.exp_neg,
    ← Complex.ofReal_exp, Real.exp_log hN, mul_comm]

private theorem corootWeight_uniformizer_pow (z : ℂ) (k : ℕ) :
    (W z ((I (kpFiniteUniformizer v)) ^ n) : ℂ) ^ k =
      ((N : ℂ) ^ (n * k))⁻¹ * spectralVariable (topologicalData v) z ^ k := by
  have hN : 0 < N := by exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  have hnorm : ((IdeleAbsoluteValue.full K (I (kpFiniteUniformizer v)) : ℝ≥0) : ℝ) = N⁻¹ := by
    rw [coe_full_kpPlaceIdeleInclusion_inl, LocalFieldData.normalizedAbsUnits_coe,
      Langlands.BaseChange.GeneralLinearActual.normalizedAbs_ofInstances,
      LocalField.residueNormalizedAbsoluteValue_of_ord_one F (kpFiniteUniformizer_ord v), residue_eq]
  have hz : (W z ((I (kpFiniteUniformizer v)) ^ n) : ℂ) =
      ((N : ℂ) ^ n)⁻¹ * spectralVariable (topologicalData v) z := by
    rw [map_pow, Units.val_pow_eq_pow_val, kpSimpleCorootWeight_apply]
    change ((↑(((IdeleAbsoluteValue.full K (I (kpFiniteUniformizer v)) : ℝ≥0) : ℝ)) : ℂ) ^
      (1 + z / (n : ℂ))) ^ n = _
    rw [hnorm,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hN.ne')),
      ← Complex.exp_nat_mul, ← Complex.ofReal_log (inv_nonneg.mpr hN.le), Real.log_inv,
      Complex.ofReal_neg, spectralVariable, residueCardinality_eq]
    have hQ : (N : ℂ) = Complex.exp (Real.log N : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hN]
    conv_rhs => rw [hQ, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp
    ring
  rw [hz, mul_pow, inv_pow, pow_mul]

variable {i j : Fin r} (hne : i ≠ j) (S : Finset (KTheory.NumberFieldPlace K))

local notation "L" => kpAdelicCorootLift D₀ hne
local notation "R" => fun x => kpSimpleSelectedBruhatRemainder D₀ hne S ∅ x

set_option maxHeartbeats 600000 in
/-- The tame slice of the simple integral has the trivial spherical factor
when the coroot weight is covariant under `n`th powers. The original selected
coordinates are fixed. -/
def KPSimpleTameSphericalSliceStatement : Prop :=
  (∀ w : V, ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K w)ˣ),
    ρ w (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ w a b)⁻¹) →
  q ∉ S → q ∈ kpNumberFieldTamePlaces n →
  ∀ (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
  ∀ (f : E → ℂ) (g : E) (x : ∀ w : S, placeCompletion K w.val) (z : ℂ), 0 < z.re →
    (∀ a y, f (inl (D₀).cocycle a * y) = (ε a : ℂ) * f y) →
    (∀ y k, k ∈ (D₀).liftedLevelAway (S : Set V) → f (y * k * g) = f (y * g)) →
    (∀ (a : Ideles K) y, f (L (a ^ n) * y) = (W z (a ^ n) : ℂ) * f y) →
    letI : MeasurableSpace F := borel _
    ∀ (ν : Measure F) [ν.IsAddHaarMeasure], ν ((valuation F).integer : Set F) = 1 →
    ∀ (φ : F → ℂ), Integrable φ ν →
    (∀ t, t ∈ kpNumberFieldIntegralRings q → φ t = f (R x * g)) →
    (∀ (t : Fˣ), (t⁻¹ : Fˣ).val ∈ kpNumberFieldIntegralRings q →
      (t : F) ∉ kpNumberFieldIntegralRings q → φ t = f (L (I t⁻¹) * R x * g)) →
    ∫ t, φ t ∂ν = (kpFiniteEulerRatio v z)⁻¹ * f (R x * g)

set_option maxHeartbeats 1500000 in
/-- The unit character cancels the shells whose orders are indivisible by the degree. -/
theorem kpSimpleTameSphericalSlice : KPSimpleTameSphericalSliceStatement hζ c hc ρ hJ s hs v hne S := by
  intro hcoeff hq hv ε hε f g x z hz hgen hright hpow ν hνHaar hν φ hφ h0 htail
  let : MeasurableSpace F := borel _
  let : BorelSpace F := ⟨rfl⟩
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coeff_pow
  have hOne (w : V) : kpLocalCorootLift ((D₀).localCocycle w) n hne 1 = 1 := by
    have hn : (n : placeCompletion K w) ≠ 0 := by
      rw [← map_natCast (algebraMap K (placeCompletion K w))]
      exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
    simpa only [inv_mul_cancel, inv_one] using
      (kpLocalWeylRootLift_inv_mul ((D₀).localCocycle w) hA hn hne 1).symm
  let C (a : Fˣ) := f (L (I a) * R x * g)
  have hEmbed (a : Fˣ) := kpAdelicCorootLift_placeIdeleInclusion D₀ hA hne hOne q a
  have hMul (a b : Fˣ) (hb : b ∈ FML.unitGroup F) : C (a * b) = (ε (H a b) : ℂ) * C a := by
    have h := kpLevelNormalizedCorootLift_defect (hc q) (ρ q) (s q) H c
      (kpFinitePlace_natCast_ne_zero (n := n) v) hA hne a b
    rw [hcoeff] at h
    change kpLocalCorootLift ((D₀).localCocycle q) n hne a *
      kpLocalCorootLift ((D₀).localCocycle q) n hne b *
      (kpLocalCorootLift ((D₀).localCocycle q) n hne (a * b))⁻¹ =
        inl ((D₀).localCocycle q) (H a b)⁻¹ at h
    have he : L (I a) * L (I b) * (L (I (a * b)))⁻¹ = inl (D₀).cocycle (H a b)⁻¹ := by
      rw [hEmbed a, hEmbed b, hEmbed (a * b), ← map_mul, ← map_inv, ← map_mul, h,
        RestrictedProductCocycleData.localEmbedding_inl]
    have hprod : L (I (a * b)) = inl (D₀).cocycle (H a b) * (L (I a) * L (I b)) := by
      have hh := (mul_inv_eq_iff_eq_mul.mp he)
      rw [hh, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    have hb' : b ∈ (kpNumberFieldIntegralRings q).toSubmonoid.units := by
      have hb₀ : 0 ≤ FML.ord F (b : F) := by rw [FML.ord_unitGroup F b hb]
      have hb₁ : 0 ≤ FML.ord F ((b⁻¹ : Fˣ) : F) := by
        rw [Units.val_inv_eq_inv_val, (FML.ord F).map_inv, FML.ord_unitGroup F b hb, neg_zero]
      exact ⟨(mem_integralRings_iff_order_nonneg v _).mpr hb₀,
        (mem_integralRings_iff_order_nonneg v _).mpr hb₁⟩
    have hk : L (I b) ∈ (D₀).liftedLevelAway (S : Set V) := by
      rw [hEmbed]
      exact kpLocalEmbedding_mem_liftedLevelAway D₀ S hq
        (kpSimpleLocalCorootLift_mem_liftedLevel D₀ q hv hne b hb')
    have hCommute : Commute (L (I b)) (R x) := by
      rw [hEmbed]
      exact kpSimpleSelectedBruhatRemainder_commute_localEmbedding D₀ hne S ∅ x hq _
    simp only [C, hprod, mul_assoc, hgen]
    rw [← mul_assoc (L (I b)), hCommute.eq]
    exact congrArg (_ * ·) (by simpa only [mul_assoc] using hright (L (I a) * R x) (L (I b)) hk)
  have htail' (t : Fˣ) {e : ℤ} (he : e < 0) (ht : FML.ord F (t : F) = (e : WithTop ℤ)) :
      φ t = C t⁻¹ := by
    apply htail
    · rw [mem_integralRings_iff_order_nonneg, Units.val_inv_eq_inv_val, (FML.ord F).map_inv, ht]
      exact_mod_cast (neg_nonneg.mpr he.le)
    · rw [mem_integralRings_iff_order_nonneg v, ht]
      exact not_le.mpr (by exact_mod_cast he)
  have h0' (t : F) (ht : 0 ≤ FML.ord F t) : φ t = f (R x * g) :=
    h0 t ((mem_integralRings_iff_order_nonneg v t).mpr ht)
  have hcancel (e : ℤ) (he : e < 0) (hd : ¬ (n : ℤ) ∣ e) :
      ∃ (a : Fˣ) (b : ℂ), a ∈ FML.unitGroup F ∧ b ≠ 1 ∧
        ∀ t : F, FML.ord F t = (e : WithTop ℤ) → φ (a * t) = b * φ t := by
    let k := (-e).toNat
    let b₀ := kpFiniteUniformizer v ^ k
    have hk : (k : ℤ) = -e := Int.toNat_of_nonneg (by omega)
    have hb₀ : FML.ord F (b₀ : F) = ((-e : ℤ) : WithTop ℤ) := by
      simpa only [b₀, Units.val_pow_eq_pow_val, hk] using order_pow_uniformizer v k
    have hN : ¬ (n : ℤ) ∣ -e := by simpa using hd
    obtain ⟨a, ha, hne₁⟩ : ∃ a ∈ FML.unitGroup F, H b₀ a ≠ 1 := by
      by_contra! h
      exact hN ((placePairing_unit_iff hζ v hv b₀ (-e) hb₀).mp h)
    have haInv : a⁻¹ ∈ FML.unitGroup F := inv_mem ha
    refine ⟨a⁻¹, (ε (H b₀ a) : ℂ), haInv, ?_, ?_⟩
    · exact fun h => hne₁ (hε (Units.ext (by simpa only [map_one, Units.val_one] using h)))
    · intro t ht
      have ht₀ : t ≠ 0 := (FML.ord_ne_top_iff F).mp (by rw [ht]; exact WithTop.coe_ne_top)
      let b := Units.mk0 t ht₀
      have ht' : FML.ord F (a⁻¹ * b : Fˣ).val = (e : WithTop ℤ) := by
        rw [Units.val_mul, FML.ord_mul, FML.ord_unitGroup F _ haInv, zero_add]
        exact ht
      have hbInv : FML.ord F (b⁻¹ : Fˣ).val = ((-e : ℤ) : WithTop ℤ) := by
        rw [Units.val_inv_eq_inv_val, (FML.ord F).map_inv, show (b : F) = t from rfl, ht, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      let u := b⁻¹ / b₀
      have hu : u ∈ FML.unitGroup F := unitGroup_of_order_zero v u (by
        rw [show (u : F) = ↑b⁻¹ / (b₀ : F) from Units.val_div_eq_div_val _ _,
          (FML.ord F).map_div, hbInv, hb₀]
        change ((-e - -e : ℤ) : WithTop ℤ) = 0
        rw [sub_self]
        rfl)
      have hpair : H b⁻¹ a = H b₀ a := by
        have hu' : H u a = 1 := (placePairing_unit_iff hζ v hv u 0
          (FML.ord_unitGroup F u hu)).mpr (dvd_zero _) a ha
        rw [show b⁻¹ = u * b₀ by simp [u], map_mul, MonoidHom.mul_apply, hu', one_mul]
      change φ ((a⁻¹ * b : Fˣ) : F) = _ * φ (b : F)
      rw [htail' (a⁻¹ * b) he ht', htail' b he ht, mul_inv_rev, inv_inv, hMul _ _ ha, hpair]
  have hResidue : ((residueUnit F : ℝ≥0) : ℂ) = (N : ℂ) := by simp [residueUnit_val, residue_eq]
  have hgood (t : F) (j : ℕ)
      (ht : FML.ord F t = ((-((n * (j + 1) : ℕ) : ℤ) : ℤ) : WithTop ℤ)) :
      φ t = (((residueUnit F : ℝ≥0) : ℂ) ^ (n * (j + 1)))⁻¹ *
        spectralVariable (topologicalData v) z ^ (j + 1) * f (R x * g) := by
    have ht₀ : t ≠ 0 := (FML.ord_ne_top_iff F).mp (by rw [ht]; exact WithTop.coe_ne_top)
    let b := Units.mk0 t ht₀
    let a := kpFiniteUniformizer v ^ (j + 1)
    let u := b⁻¹ / a ^ n
    have ha : FML.ord F ((a ^ n : Fˣ) : F) = (((n * (j + 1) : ℕ) : ℤ) : WithTop ℤ) := by
      rw [← pow_mul, mul_comm (j + 1), Units.val_pow_eq_pow_val]
      exact order_pow_uniformizer v _
    have hbInv : FML.ord F (b⁻¹ : Fˣ).val = (((n * (j + 1) : ℕ) : ℤ) : WithTop ℤ) := by
      rw [Units.val_inv_eq_inv_val, (FML.ord F).map_inv, show (b : F) = t from rfl, ht]
      change ((-(-((n * (j + 1) : ℕ) : ℤ)) : ℤ) : WithTop ℤ) = _
      rw [neg_neg]
    have hu : u ∈ FML.unitGroup F := unitGroup_of_order_zero v u (by
      rw [show (u : F) = ↑b⁻¹ / ((a ^ n : Fˣ) : F) from Units.val_div_eq_div_val _ _,
        (FML.ord F).map_div, hbInv, ha]
      change ((((n * (j + 1) : ℕ) : ℤ) - ((n * (j + 1) : ℕ) : ℤ) : ℤ) : WithTop ℤ) = 0
      rw [sub_self]
      rfl)
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have htNeg : (-((n * (j + 1) : ℕ) : ℤ) : ℤ) < 0 :=
      neg_neg_of_pos (by exact_mod_cast Nat.mul_pos hn (Nat.succ_pos j))
    have hpair : H (a ^ n) u = 1 := by
      rw [map_pow, MonoidHom.pow_apply, hA]
    change φ (b : F) = _
    rw [htail' b htNeg ht, show b⁻¹ = a ^ n * u by simp [u, div_eq_mul_inv, mul_comm],
      hMul _ _ hu, hpair, map_one, Units.val_one, one_mul]
    simp only [C, mul_assoc]
    have hpa : I (a ^ n) = (I a) ^ n := map_pow I a n
    rw [hpa, hpow (I a) (R x * g)]
    have haI : I a = (I (kpFiniteUniformizer v)) ^ (j + 1) := map_pow I _ _
    rw [haI, ← pow_mul, mul_comm (j + 1), pow_mul, map_pow, Units.val_pow_eq_pow_val,
      corootWeight_uniformizer_pow, hResidue, mul_assoc]
  rw [kpSphericalShellAveraging ν (kpFiniteUniformizer v) (kpFiniteUniformizer_ord v)
    n (Nat.pos_of_ne_zero (NeZero.ne n)) φ _ _ hφ (spectralVariable_norm_lt_one v hz) h0' hcancel hgood,
    hν, ENNReal.toReal_one, Complex.ofReal_one, one_mul, kpFiniteEulerRatio, inv_div,
    spectralVariable_succ, hResidue]

end Langlands.KazhdanPatterson.WeilHilbertSymbol
