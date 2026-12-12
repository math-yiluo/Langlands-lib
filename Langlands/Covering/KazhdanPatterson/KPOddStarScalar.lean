import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof
import Langlands.Covering.KazhdanPatterson.KPRootPowerHeckeExistence
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.KPHeckeOrbitalDescent
import Langlands.BaseChange.GeneralLinearConjugationInduction

/-! # Scalar covariance of the star lift and the Hecke orbital identity -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar scalarToCenter)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open MeasureTheory QuotientIntegration TraceFormula
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

private theorem choose_two_odd (hodd : Odd n) : ∃ m, n.choose 2 = n * m := by
  obtain ⟨m, hm⟩ := hodd
  exact ⟨m, by
    rw [Nat.choose_two_right, show n - 1 = 2 * m by omega,
      show n * (2 * m) = 2 * (n * m) by ring, Nat.mul_div_cancel_left _ two_pos]⟩

/-- In odd degree, scalar multiplication of a base element multiplies its corrected star lift
by the section at the corresponding scalar `n`-th power. -/
theorem kpTwistedStarMap_scalar_mul_of_odd (hn : (n : F) ≠ 0) (hodd : Odd n)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t u : Fin r → Fˣ, (κ.pointwiseMul (determinantTwist H c))
      (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (a : Fˣ) (g : GeneralLinear r F) :
    let σ := κ.pointwiseMul (determinantTwist H c)
    kpTwistedStarMap hn κ H c (scalar a * g) =
      scalarPowerLift σ n a * kpTwistedStarMap hn κ H c g := by
  let σ := κ.pointwiseMul (determinantTwist H c)
  let x := sectionMap σ (scalar a)
  let y := sectionMap σ g
  obtain ⟨m, hm⟩ := choose_two_odd hodd
  have hcorr (g' : GeneralLinear r F) : kpDeterminantStarCorrection H c g' = 1 := by
    unfold kpDeterminantStarCorrection
    rw [← Nat.choose_two_right, hm, Nat.cast_mul,
      show -(c * ((n : ℤ) * (m : ℤ))) = (n : ℤ) * (-(c * (m : ℤ))) by ring,
      zpow_mul, zpow_natCast, hA, one_zpow]
  have hstar (g' : GeneralLinear r F) : kpTwistedStarMap hn κ H c g' = kpNthPowerLift σ n g' := by
    unfold kpTwistedStarMap kpStarMap
    rw [hcorr, map_one, one_mul, dite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
  have hscalar : x ^ n = scalarPowerLift σ n a := by
    change (sectionMap σ (scalar a)) ^ n = sectionMap σ (scalar (a ^ n))
    rw [← diagonalUnits_const_eq_scalar (r := r) a, sectionMap_diagonalUnits_pow σ H c hσ, hm,
      pow_mul, hA, one_pow, map_one, one_mul]
    exact congrArg (sectionMap σ) (diagonalUnits_const_eq_scalar (a ^ n))
  have hkernel : projection σ ⁅x, y⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    rw [show projection σ x = scalar a from projection_sectionMap σ _,
      show projection σ y = g from projection_sectionMap σ _]
    exact Matrix.GeneralLinearGroup.scalar_commute a g
  have hxy := mul_pow_mul_commutatorElement_pow_choose (σ.ker_projection_le_center hkernel) n
  rw [hm, pow_mul, σ.ker_projection_pow n hA _ hkernel, one_pow, mul_one] at hxy
  have hproj : projection σ (x * y) = scalar a * g := by
    simp only [x, y, map_mul, projection_sectionMap]
  change _ = scalarPowerLift σ n a * _
  rw [hstar, hstar, ← hproj, ← pow_eq_kpNthPowerLift σ hA, hxy, hscalar]
  rfl

private theorem conj_center_mul {G : Type*} [Group G] (z : Subgroup.center G) (g x : G) :
    x⁻¹ * (z.val * g) * x = z.val * (x⁻¹ * g * x) := by
  rw [← mul_assoc x⁻¹, Subgroup.mem_center_iff.mp z.property x⁻¹, mul_assoc z.val,
    mul_assoc z.val]

private theorem centralizer_center_mul {G : Type*} [Group G] (z : Subgroup.center G) (g : G) :
    twistedCentralizer (MonoidHom.id G) (z.val * g) = twistedCentralizer (MonoidHom.id G) g := by
  ext x
  simp only [mem_twistedCentralizer, MonoidHom.id_apply, conj_center_mul, mul_right_inj]

/-- The identity on representatives identifies the centralizer quotients of a matrix and
its scalar multiple. -/
def kpScalarQuotient (a : Fˣ) (g : GeneralLinear r F) :
    LeftQuotient (BaseChange.glCentralizer g) ≃ₜ
      LeftQuotient (BaseChange.glCentralizer (scalar a * g)) :=
  Homeomorph.Quotient.congr (Homeomorph.refl _) fun x y => by
    have h := centralizer_center_mul (scalarToCenter a) g
    change BaseChange.glCentralizer (scalar a * g) = BaseChange.glCentralizer g at h
    simp only [QuotientGroup.rightRel_apply, Homeomorph.refl_apply, id_eq, h]

/-- Translation of a spherical coset function by a central element acts through the inverse
central character. -/
theorem IsSphericalCosetFunction.center_mul {G C : Type*} [Group G] [Group C]
    {K : Subgroup G} {ζ : C →* G} {χ : C →* ℂˣ} {x : G} {b : ℂ} {f : G → ℂ}
    (hf : IsSphericalCosetFunction K ζ χ x b f) (hζ : ∀ z, ζ z ∈ Subgroup.center G)
    (z : C) (g : G) : f (ζ z * g) = ((χ z)⁻¹ : ℂˣ) * f g := by
  have htranslate (w c : C) (k₁ k₂ : G) :
      ζ w * (k₁ * x * ζ c * k₂) = k₁ * x * ζ (w * c) * k₂ := by
    rw [map_mul, ← mul_assoc, ← mul_assoc (ζ w),
      ← Subgroup.mem_center_iff.mp (hζ w) (k₁ * x), mul_assoc]
    simp only [mul_assoc]
  by_cases hg : ∃ k₁ ∈ K, ∃ k₂ ∈ K, ∃ c, g = k₁ * x * ζ c * k₂
  · obtain ⟨k₁, hk₁, k₂, hk₂, c, rfl⟩ := hg
    rw [htranslate, hf.1 k₁ hk₁ k₂ hk₂, hf.1 k₁ hk₁ k₂ hk₂, map_mul, mul_inv_rev]
    push_cast
    ring
  · have hg' : ¬ ∃ k₁ ∈ K, ∃ k₂ ∈ K, ∃ c, ζ z * g = k₁ * x * ζ c * k₂ := by
      rintro ⟨k₁, hk₁, k₂, hk₂, c, he⟩
      refine hg ⟨k₁, hk₁, k₂, hk₂, z⁻¹ * c, ?_⟩
      rw [← htranslate, ← he, map_inv, inv_mul_cancel_left]
    rw [hf.2 _ hg', hf.2 _ hg, mul_zero]

private theorem section_commute_star (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (g x : GeneralLinear r F) (hx : x ∈ BaseChange.glCentralizer g) :
    Commute (sectionMap (κ.pointwiseMul (determinantTwist H c)) x)
      (kpTwistedStarMap hn κ H c g) := by
  rw [BaseChange.glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx
  apply commute_kpTwistedStarMap_of_commute_projection
  rwa [projection_sectionMap]

/-- A scalar change of the base point preserves the Hecke orbital identity if its effect on
the star lift is multiplication by the lift of the scalar power. -/
theorem kpHeckeIntegralIdentity_of_scalar_mul (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ u : rootsOfUnity n F, u ^ n = 1) (a : Fˣ) (g : GeneralLinear r F) :
    let σ := κ.pointwiseMul (determinantTwist H c)
    let z : Subgroup.center σ.Extension :=
      ⟨scalarPowerLift σ n a, scalarPowerLift_mem_center σ n hA a⟩
    ∀ (φ : GeneralLinear r F → ℂ) (φt : σ.Extension → ℂ)
      (χ : Fˣ →* ℂˣ) (χt : Subgroup.center σ.Extension →* ℂˣ),
    χt z = χ a →
    (∀ y, φ (scalar a * y) = ((χ a)⁻¹ : ℂˣ) * φ y) →
    (∀ y, φt (z.val * y) = ((χt z)⁻¹ : ℂˣ) * φt y) →
    kpTwistedStarMap hn κ H c (scalar a * g) = z.val * kpTwistedStarMap hn κ H c g →
    KPHeckeIntegralIdentity σ φ φt (scalar a * g) (kpTwistedStarMap hn κ H c (scalar a * g)) →
    KPHeckeIntegralIdentity σ φ φt g (kpTwistedStarMap hn κ H c g) := by
  intro σ z φ φt χ χt hχ hφ hφt hstar h ν hν hInv
  let e := kpScalarQuotient a g
  have hregular : (Measure.map e ν).Regular := by
    let := hν
    exact Measure.Regular.map e
  have hinv (x : GeneralLinear r F) :
      MeasurePreserving (rightTranslate (BaseChange.glCentralizer (scalar a * g)) x)
        (Measure.map e ν) (Measure.map e ν) := by
    let R := rightTranslate (BaseChange.glCentralizer g) x
    let R' := rightTranslate (BaseChange.glCentralizer (scalar a * g)) x
    refine ⟨R'.continuous.measurable, ?_⟩
    have he : R' ∘ e = e ∘ R := by
      funext q
      induction q using Quotient.inductionOn with
      | h y => rfl
    change Measure.map R' (Measure.map e ν) = Measure.map e ν
    rw [Measure.map_map R'.continuous.measurable e.continuous.measurable, he,
      ← Measure.map_map e.continuous.measurable R.continuous.measurable, (hInv x).map_eq]
  let M : ℂ := ((χ a)⁻¹ : ℂˣ)
  have hbase : orbitalIntegral (scalar a * g) (Measure.map e ν) φ =
      M * orbitalIntegral g ν φ := by
    change (∫ q, twistedOrbitFunction (MonoidHom.id _) (scalar a * g) φ q
        ∂Measure.map e.toMeasurableEquiv ν) =
      M * ∫ q, twistedOrbitFunction (MonoidHom.id _) g φ q ∂ν
    rw [integral_map_equiv, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    induction q using Quotient.inductionOn with
    | h y =>
      change φ (y⁻¹ * ((scalarToCenter a).val * g) * y) = M * φ (y⁻¹ * g * y)
      rw [conj_center_mul]
      exact hφ _
  have hcover : coverOrbitalIntegral σ (scalar a * g) (kpTwistedStarMap hn κ H c (scalar a * g))
      (Measure.map e ν) φt = M * coverOrbitalIntegral σ g (kpTwistedStarMap hn κ H c g) ν φt := by
    have hc := section_commute_star hn κ H c
    rw [coverOrbitalIntegral_eq_integral_coverOrbitFunction σ _ _ (hc (scalar a * g)),
      coverOrbitalIntegral_eq_integral_coverOrbitFunction σ _ _ (hc g)]
    change (∫ q, coverOrbitFunction σ (scalar a * g) _ _ φt q ∂Measure.map e.toMeasurableEquiv ν) =
      M * ∫ q, coverOrbitFunction σ g _ _ φt q ∂ν
    rw [integral_map_equiv, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    induction q using Quotient.inductionOn with
    | h y =>
      let Y := sectionMap σ y
      change φt (Y⁻¹ * kpTwistedStarMap hn κ H c (scalar a * g) * Y) =
        M * φt (Y⁻¹ * kpTwistedStarMap hn κ H c g * Y)
      rw [hstar, conj_center_mul, hφt, hχ]
  have hpow : (scalar a * g) ^ n = scalar (a ^ n) * g ^ n := by
    have hg : Commute (scalar a) g := Matrix.GeneralLinearGroup.scalar_commute a g
    rw [hg.mul_pow, map_pow]
  have hp := h (Measure.map e ν) hregular hinv
  rw [hbase, hcover, hpow, kpWeylDiscriminantFactor, BaseChange.weylDiscriminant_scalar_mul,
    kpWeylDiscriminantFactor, BaseChange.weylDiscriminant_scalar_mul] at hp
  apply mul_left_cancel₀ (show M ≠ 0 from Units.ne_zero _)
  rw [mul_left_comm M, mul_left_comm M]
  exact hp

/-- In odd degree the unit orbital identity at a scalar multiple implies the identity at
the original element, with the same base and covering central characters. -/
theorem kpHeckeIntegralIdentity_unit_of_scalar_mul_of_odd (hn : (n : F) ≠ 0) (hodd : Odd n)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ u : rootsOfUnity n F, u ^ n = 1)
    (hσ : ∀ t u : Fin r → Fˣ, (κ.pointwiseMul (determinantTwist H c))
      (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (a : Fˣ) (g : GeneralLinear r F) :
    let σ := κ.pointwiseMul (determinantTwist H c)
    let z : Subgroup.center σ.Extension :=
      ⟨scalarPowerLift σ n a, scalarPowerLift_mem_center σ n hA a⟩
    ∀ (K : Subgroup (GeneralLinear r F)) (Kt : Subgroup σ.Extension)
      (φ : GeneralLinear r F → ℂ) (φt : σ.Extension → ℂ)
      (χ : Fˣ →* ℂˣ) (χt : Subgroup.center σ.Extension →* ℂˣ),
    χt z = χ a →
    IsSphericalCosetFunction K scalar χ 1 1 φ →
    IsSphericalCosetFunction Kt (Subgroup.center σ.Extension).subtype χt 1 1 φt →
    KPHeckeIntegralIdentity σ φ φt (scalar a * g) (kpTwistedStarMap hn κ H c (scalar a * g)) →
    KPHeckeIntegralIdentity σ φ φt g (kpTwistedStarMap hn κ H c g) := by
  intro σ z K Kt φ φt χ χt hχ hφ hφt h
  exact kpHeckeIntegralIdentity_of_scalar_mul hn κ H c hA a g φ φt χ χt hχ
    (hφ.center_mul (fun u => (scalarToCenter u).property) a)
    (hφt.center_mul Subtype.property z)
    (kpTwistedStarMap_scalar_mul_of_odd hn hodd κ H c hA hσ a g) h

end Langlands.KazhdanPatterson
