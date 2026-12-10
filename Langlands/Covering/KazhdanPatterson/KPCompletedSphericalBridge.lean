import Langlands.Covering.KazhdanPatterson.KPSphericalComplement

/-! # Completion of a partial spherical quotient for a Hecke character -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.HeckeEulerProduct
open Langlands.Global.HeckeFunctionalEquation LocalFactor.Archimedean LocalFactor.PadicAbelian
open IsDedekindDomain
open scoped NNReal

universe u

variable {K : Type u} [Field K] [NumberField K]

private theorem realCharacterExponent_re_of_norm_onIdeles
    {χ : HeckeCharacter K} {β : ℝ}
    (hχ : ∀ x : Ideles K,
      ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β)
    {v : InfinitePlace K} (hv : v.IsReal) {d : RealCharacterData}
    (hd : IsRealCharacterPresentation hv (χ.infiniteComponent v) d) : d.exponent.re = β := by
  let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv
  let y : ℝˣ := Units.mk0 2 two_ne_zero
  let x : (InfiniteCompletion K v)ˣ := Units.map e.symm.toMonoidHom y
  have hx : Units.map e.toMonoidHom x = y := by
    ext
    simp [x]
  have hnorm : ‖x.val‖ = 2 := by
    have h := (NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
      hv).norm_map_of_map_zero (map_zero _) x.val
    change ‖e x.val‖ = ‖x.val‖ at h
    simpa [x, y, Real.norm_eq_abs] using h.symm
  have h := hχ (infiniteIdeleInclusion K v x)
  rw [IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion, hnorm, hv.mult_eq_one, pow_one] at h
  change ‖(χ.infiniteComponent v x : ℂ)‖ = (2 : ℝ) ^ β at h
  rw [← hd x, hx, d.character_eq] at h
  have htwo : (0 : ℝ) < 2 := by norm_num
  simp only [y, Units.val_mk0, abs_of_pos htwo, div_self htwo.ne', Complex.ofReal_one, one_pow,
    one_mul] at h
  rw [Complex.norm_cpow_eq_rpow_re_of_pos two_pos] at h
  exact (Real.rpow_right_inj two_pos (by norm_num)).mp h

private theorem complexCharacterExponent_re_of_norm_onIdeles
    {χ : HeckeCharacter K} {β : ℝ}
    (hχ : ∀ x : Ideles K,
      ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β)
    {v : InfinitePlace K} (hv : v.IsComplex) {d : ComplexCharacterData}
    (hd : IsComplexCharacterPresentation hv (χ.infiniteComponent v) d) :
    d.exponent.re = β := by
  let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv
  have htwo : ((2 : ℝ) : ℂ) ≠ 0 := by norm_num
  let y : ℂˣ := Units.mk0 ((2 : ℝ) : ℂ) htwo
  let x : (InfiniteCompletion K v)ˣ := Units.map e.symm.toMonoidHom y
  have hx : Units.map e.toMonoidHom x = y := by
    ext
    simp [x]
  have hnorm : ‖x.val‖ = 2 := by
    have h := (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding
      v).norm_map_of_map_zero (map_zero _) x.val
    change ‖e x.val‖ = ‖x.val‖ at h
    simpa [x, y, Real.norm_eq_abs] using h.symm
  have h := hχ (infiniteIdeleInclusion K v x)
  rw [IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion, hnorm, hv.mult_eq_two] at h
  change ‖(χ.infiniteComponent v x : ℂ)‖ = ((2 : ℝ) ^ (2 : ℕ)) ^ β at h
  rw [← hd x, hx, d.character_eq] at h
  have htwoR : (0 : ℝ) < 2 := by norm_num
  simp only [y, Units.val_mk0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htwoR, div_self htwo,
    one_zpow, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos htwoR, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at h
  rw [← Real.rpow_natCast, ← Real.rpow_mul htwoR.le] at h
  have he := (Real.rpow_right_inj two_pos (by norm_num)).mp h
  norm_num at he
  linarith

private theorem norm_coeff_lt_one_of_norm_onIdeles {χ : HeckeCharacter K} {β : ℝ}
    (hχ : ∀ x : Ideles K,
      ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β)
    (v : FinitePlace K) {s : ℂ} (hs : 0 < β + s.re) : ‖coeff χ v s‖ < 1 := by
  refine (norm_coeff_le χ (norm_finiteComponent_uniformizer_of_norm_onIdeles hχ) v s).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg ?_ (neg_neg_of_pos hs))
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

/-- Every complementary reciprocal factor is nonzero when the real part of the twisted
absolute exponent is positive. -/
theorem kpSphericalComplementDenominator_ne_zero_of_norm_onIdeles
    {χ : HeckeCharacter K} {β : ℝ}
    (hχ : ∀ x : Ideles K,
      ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β)
    {dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData}
    {dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData}
    (hR : ∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v))
    (hC : ∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v))
    (S : Finset (FinitePlace K)) {s : ℂ} (hs : 0 < β + s.re) :
    kpSphericalComplementDenominator χ dR dC S s ≠ 0 := by
  classical
  unfold kpSphericalComplementDenominator
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
    (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)) (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
  · change (Complex.Gammaℝ (s + ((dR v).exponent + ((dR v).parity.val : ℂ))))⁻¹ ≠ 0
    refine inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
    simp only [Complex.add_re, Complex.natCast_re, realCharacterExponent_re_of_norm_onIdeles hχ v.2
      (hR v)]
    linarith [Nat.cast_nonneg (α := ℝ) (dR v).parity.val]
  · change (Complex.Gammaℂ (s + ((dC v).exponent + ((dC v).weight.natAbs : ℂ) / 2)))⁻¹ ≠ 0
    refine inv_ne_zero (Gammaℂ_ne_zero_of_re_pos ?_)
    have hp : 0 ≤ (((dC v).weight.natAbs : ℂ) / 2).re := by
      rw [show (((dC v).weight.natAbs : ℂ) / 2) =
          ((((dC v).weight.natAbs : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      positivity
    simp only [Complex.add_re, complexCharacterExponent_re_of_norm_onIdeles hχ v.2 (hC v)]
    linarith
  · intro h
    have he := sub_eq_zero.mp h
    simpa [← he] using (norm_coeff_lt_one_of_norm_onIdeles hχ v hs)

/-- Completion of a partial spherical quotient by complementary reciprocal factors. The
half-plane for the Euler product comparison is uniform in the omitted finite places. -/
def HasKPPartialSphericalCompletion (χ : HeckeCharacter K) (Λ : ℂ → ℂ) (β : ℝ) : Prop :=
  ∃ (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData) (B : ℝ),
    (∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v)) ∧
    (∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v)) ∧
    (∀ S s, 0 < β + s.re → kpSphericalComplementDenominator χ dR dC S s ≠ 0) ∧
    ∀ S s, B < s.re → Λ s ≠ 0 ∧
      Λ (s + 1) * kpPartialSphericalFactor χ S s = Λ s *
        (kpSphericalComplementDenominator χ dR dC S s /
          kpSphericalComplementDenominator χ dR dC S (s + 1))

/-- Complete the partial spherical factor with prescribed archimedean presentations
and a completed Euler product for those presentations. -/
theorem kpPartialSphericalFactor_completion_of_hasProd
    {χ : HeckeCharacter K} {Λ : ℂ → ℂ} {β B₀ : ℝ}
    (hχ : ∀ x : Ideles K,
      ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β)
    {dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData}
    {dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData}
    (hfull : by
      classical
      exact ∀ s : ℂ, B₀ < s.re →
        HasProd (fun v => lFactor (topologicalData v) (χ.finiteComponent v) s)
          (Λ s * ((∏ v, (dR v).lFactor.denominator s) * ∏ v, (dC v).lFactor.denominator s))) :
    ∃ B : ℝ, ∀ S s, B < s.re → Λ s ≠ 0 ∧
      Λ (s + 1) * kpPartialSphericalFactor χ S s = Λ s *
        (kpSphericalComplementDenominator χ dR dC S s /
          kpSphericalComplementDenominator χ dR dC S (s + 1)) := by
  classical
  obtain ⟨B₁, hpartial⟩ := exists_hasProd_lFactor_subtype χ
  obtain ⟨B₂, hratio⟩ := exists_hasProd_kpPartialSphericalFactor χ
  let B := max (max B₀ B₁) (max B₂ (-β))
  let D := kpSphericalComplementDenominator χ dR dC
  refine ⟨B, ?_⟩
  have heuler (S : Finset (FinitePlace K)) (t : ℂ) (ht : B < t.re) :
      HasProd (fun v : {v : FinitePlace K // v ∉ S} =>
        lFactor (topologicalData v.1) (χ.finiteComponent v.1) t) (Λ t * D S t) ∧
      Λ t * D S t ≠ 0 := by
    have ht₀ := (le_max_left B₀ B₁).trans (le_max_left _ _) |>.trans_lt ht
    have ht₁ := (le_max_right B₀ B₁).trans (le_max_left _ _) |>.trans_lt ht
    have htpos : 0 < β + t.re := by
      have := (le_max_right B₂ (-β)).trans (le_max_right _ _) |>.trans_lt ht
      linarith
    obtain ⟨P, hPne, hP⟩ := hpartial (S : Set (FinitePlace K))ᶜ t ht₁
    have he := ((S.hasProd (fun v => lFactor (topologicalData v) (χ.finiteComponent v) t)).mul_compl hP).unique
      (hfull t ht₀)
    let Q := ∏ v ∈ S, (1 - coeff χ v t)
    have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ h => by
      have eq := sub_eq_zero.mp h
      simpa [← eq] using norm_coeff_lt_one_of_norm_onIdeles hχ v htpos
    rw [show (∏ v ∈ S, lFactor (topologicalData v) (χ.finiteComponent v) t) = Q⁻¹ by
      simp only [Q, lFactor_eq, Finset.prod_inv_distrib]] at he
    have hEq : P = Λ t * D S t := by
      calc P = Q * (Q⁻¹ * P) := (mul_inv_cancel_left₀ hQ P).symm
        _ = Λ t * D S t := by
          rw [he]
          simp only [D, kpSphericalComplementDenominator, Q]
          ring
    rw [← hEq]
    exact ⟨hP, hPne⟩
  intro S s hs
  have hshift : B < (s + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  obtain ⟨h₀, h₀ne⟩ := heuler S s hs
  obtain ⟨h₁, h₁ne⟩ := heuler S (s + 1) hshift
  have hb₂ := (le_max_left B₂ (-β)).trans (le_max_right _ _) |>.trans_lt hs
  have hquot := (hratio S s hb₂).1.unique ((h₀.div₀ h₁ h₁ne).congr_fun fun v => by
    rw [finiteTateFactor_mul_normPower, finiteTateFactor_mul_normPower, zero_add, add_comm 1 s])
  refine ⟨left_ne_zero_of_mul h₀ne, ?_⟩
  change Λ (s + 1) * kpPartialSphericalFactor χ S s = Λ s * (D S s / D S (s + 1))
  rw [hquot, mul_div_mul_comm, ← mul_assoc, mul_div_cancel₀ _ (left_ne_zero_of_mul h₁ne)]

/-- Complete the Euler product outside `S` by the local factors at `S` and the infinite places. -/
theorem exists_kpPartialSphericalFactor_completion
    {χ : HeckeCharacter K} {Λ : ℂ → ℂ} (hΛ : χ.IsCompletedLFunction Λ) {β : ℝ}
    (hχ : ∀ x : Ideles K,
      ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β) :
    HasKPPartialSphericalCompletion χ Λ β := by
  obtain ⟨-, B₀, dR, dC, hR, hC, hfull⟩ := hΛ
  obtain ⟨B, hB⟩ := kpPartialSphericalFactor_completion_of_hasProd hχ hfull
  exact ⟨dR, dC, B, hR, hC,
    fun S _ hs => kpSphericalComplementDenominator_ne_zero_of_norm_onIdeles hχ hR hC S hs, hB⟩

end Langlands.KazhdanPatterson
