import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePower
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateAdjustmentProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateConjugationProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateValuationsProof

/-! # Constructing a Weil power for a regular virtual reference -/

open IsDedekindDomain NumberField Langlands.Global
open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

open IsDedekindDomain.HeightOneSpectrum

private theorem clear_away {M : Type} [Field M] [NumberField M] (p : ℕ) [Fact p.Prime]
    (y : M) (hy : ∀ v : HeightOneSpectrum (𝓞 M),
      v.valuation M (p : M) ≠ 1 → v.valuation M y = 1) :
    ∃ d : ℕ, d.Coprime p ∧ IsIntegral ℤ ((d : M) * y) := by
  have ha : IsAlgebraic ℤ y := by
    rw [IsFractionRing.isAlgebraic_iff ℤ ℚ M]
    exact Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨z, hz, hi⟩ := ha.exists_integral_multiple
  have hn : IsIntegral ℤ ((z.natAbs : M) * y) := by
    rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, mul_assoc]
    rw [zsmul_eq_mul] at hi
    exact (isIntegral_intCast _).mul hi
  let n := z.natAbs
  refine ⟨ordCompl[p] n, (Nat.coprime_ordCompl Fact.out (by exact Int.natAbs_ne_zero.mpr hz)).symm, ?_⟩
  obtain ⟨a, ha'⟩ := mem_integers_of_valuation_le_one (R := 𝓞 M) M ((↑(ordCompl[p] n) : M) * y)
    fun v => by
      by_cases hv : v.valuation M (p : M) = 1
      · have hb : v.valuation M ((n : M) * y) ≤ 1 :=
          v.valuation_le_one (⟨_, hn⟩ : 𝓞 M)
        rw [← Nat.ordProj_mul_ordCompl_eq_self n p] at hb
        rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, map_mul, map_pow, hv, one_pow, one_mul] at hb
        exact hb
      · rw [map_mul, hy v hv, mul_one]
        simpa only [map_natCast] using v.valuation_le_one (↑(ordCompl[p] n) : 𝓞 M)
  rw [← ha']
  exact a.property

/-- Split the virtual generator after taking a power and clear both denominators. -/
theorem virtualReferencePower
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (hD : D.IsDivision) {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (γ : D.rationalInvolution.similitudes) : VirtualReferencePowerStatement D C hD U γ := by
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (D.similitudeSubfield γ) := NumberField.of_module_finite K _
  have : IsSimpleRing A := D.simple
  intro h
  let j := D.similitudeSubfieldInvolution γ hD
  let a := (D.rationalInvolution.underlyingUnit γ : A)
  let g : D.similitudeSubfield γ := ⟨a, Algebra.self_mem_adjoin_singleton _ _⟩
  let ι := (D.similitudeSubfield γ).val.toRingHom.toRatAlgHom
  have hg : g ≠ 0 := by
    intro h
    exact (D.rationalInvolution.underlyingUnit γ).ne_zero (congrArg Subtype.val h)
  have hmult : g * j g = algebraMap ℚ _ (D.rationalInvolution.multiplier γ : ℚ) := by
    apply ι.injective
    rw [map_mul, ι.toRingHom.map_rat_algebraMap]
    exact (D.rationalInvolution.mem_similitudes_iff _).mp γ.property
  let M := ↥(D.similitudeSubfield γ)
  let e : M ≃+* M := {
    toFun := j
    invFun := j
    left_inv := j.apply_apply
    right_inv := j.apply_apply
    map_add' := j.map_add
    map_mul' := fun x y => (j.map_mul x y).trans (mul_comm _ _) }
  have hv := virtualReferenceValuations D U γ M ι g h rfl
  obtain ⟨s, π, t, hs, hpow, he, hi, hw, ht⟩ :=
    virtualWeilAdjustment M e p r (Units.mk0 g hg) h.1 (virtualReferenceConjugation D C hD γ h.2.1)
      fun v hp => ⟨(hv v hp).1, by
        change v.valuation M (g * j g) = _
        rw [hmult]
        exact (hv v hp).2⟩
  have ht' := fun v => (ht v).2
  refine ⟨s, π, t, hs, ?_, he, hi, ?_, ht', ?_⟩
  · simpa only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0] using
      congrArg (fun u : Mˣ => (u : M)) hpow
  · intro τ
    exact ⟨hi.map τ.toIntAlgHom, (isWeilNumber_algHom_apply_iff τ.toRatAlgHom).mpr hw⟩
  · obtain ⟨a, ha, ha'⟩ := clear_away p (t : M) ht'
    obtain ⟨b, hb, hb'⟩ := clear_away p (↑(t⁻¹) : M) fun v hp => by
      rw [Units.val_inv_eq_inv_val, map_inv₀, ht' v hp, inv_one]
    refine ⟨a * b, ha.mul_left hb, ?_, ?_⟩
    · rw [Nat.cast_mul, mul_comm (a : M), mul_assoc]
      exact (isIntegral_natCast _).mul ha'
    · rw [Nat.cast_mul, mul_assoc]
      exact (isIntegral_natCast _).mul hb'

end Langlands.Shimura.PEL.KottwitzPointCount
