import Langlands.AbelianVariety.FiniteField.WeilCMFieldStatement
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-! # Constructing a CM field with controlled residue degrees -/

open NumberField IsDedekindDomain Polynomial IntermediateField
open scoped ComplexConjugate

namespace Langlands.AbelianVariety

private theorem residueDegree {L : Type} [Field L] [NumberField L]
    {p b : ℕ} [hp : Fact p.Prime] (hb : 0 < b) {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ b - 1))
    (w : HeightOneSpectrum (𝓞 L)) (hw : (p : 𝓞 L) ∈ w.asIdeal) :
    b ∣ w.asIdeal.inertiaDeg ℤ := by
  have hpow : 1 < p ^ b := one_lt_pow₀ hp.out.one_lt hb.ne'
  let : NeZero (p ^ b - 1) := ⟨by omega⟩
  let : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff w.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp.out)).mpr
      (by simpa using hw)
  have hcop : (Ideal.absNorm w.asIdeal).Coprime (p ^ b - 1) := by
    rw [← Ideal.pow_inertiaDeg p]
    apply Nat.Coprime.pow_left
    rw [hp.out.coprime_iff_not_dvd, Nat.dvd_sub_iff_right hpow.le (dvd_pow_self _ hb.ne')]
    exact hp.out.not_dvd_one
  have hred := hζ.toInteger_isPrimitiveRoot.idealQuotient_mk (I := w.asIdeal)
    (Ideal.absNorm_eq_one_iff.not.mpr w.isPrime.ne_top) hcop
  let := Ideal.Quotient.field w.asIdeal
  let := Fintype.ofFinite (𝓞 L ⧸ w.asIdeal)
  have hdvd : p ^ b - 1 ∣ p ^ w.asIdeal.inertiaDeg ℤ - 1 := by
    rw [Ideal.pow_inertiaDeg p]
    change p ^ b - 1 ∣ Nat.card (𝓞 L ⧸ w.asIdeal) - 1
    rw [Nat.card_eq_fintype_card]
    exact hred.dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one _
      (hred.ne_zero (NeZero.ne _)))
  rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one] at hdvd
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra h
  have := one_lt_pow₀ hp.out.one_lt h
  omega

private theorem normSq_weil_root {q : ℕ} {α z : ℂ} (hα : IsWeilQNumber q α)
    (hz : aeval z (minpoly ℚ α) = 0) : z * conj z = (q : ℂ) := by
  have hz' := (isWeilNumber_iff.mp hα.2).2 z
    (mem_aroots.mpr ⟨minpoly.ne_zero hα.2.1, hz⟩)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz', ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

private theorem conj_on_generator {K : Type} [Field K] [NumberField K]
    {σ : K ≃ₐ[ℚ] K} {ι : K →+* ℂ} (hσ : ComplexEmbedding.IsConj ι σ)
    (x : K) (q : ℕ) (hx : ∀ φ : K →+* ℂ, φ x * conj (φ x) = (q : ℂ))
    (φ : K →+* ℂ) : conj (φ x) = φ (σ x) := by
  by_cases h : x = 0
  · simp [h]
  have hmul : x * σ x = (q : K) := by
    apply ι.injective
    rw [map_mul, map_natCast, hσ.eq]
    exact hx ι
  apply mul_left_cancel₀ ((_root_.map_ne_zero φ).mpr h)
  rw [hx, ← map_mul, hmul, map_natCast]

private theorem cm_of_root_norms (f : ℚ[X])
    (h : ∀ z ∈ f.rootSet ℂ, ∃ q : ℕ, ∀ ψ : adjoin ℚ (f.rootSet ℂ) →+* ℂ,
      ∀ x : adjoin ℚ (f.rootSet ℂ), (x : ℂ) = z → ψ x * conj (ψ x) = (q : ℂ))
    [NumberField (adjoin ℚ (f.rootSet ℂ))] [IsTotallyComplex (adjoin ℚ (f.rootSet ℂ))] :
    IsCMField (adjoin ℚ (f.rootSet ℂ)) := by
  let K := adjoin ℚ (f.rootSet ℂ)
  have : IsSplittingField ℚ K f := IntermediateField.adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits _)
  have : Normal ℚ K := Normal.of_isSplittingField f
  have : IsGalois ℚ K := {}
  obtain ⟨σ, hσ⟩ : ∃ σ : K ≃ₐ[ℚ] K, ComplexEmbedding.IsConj K.val.toRingHom σ :=
    InfinitePlace.exists_isConj_of_isRamified <|
      InfinitePlace.isRamified_iff.mpr ⟨IsTotallyComplex.isComplex _, IsTotallyReal.isReal _⟩
  apply IsCMField.of_forall_isConj K (σ := σ)
  intro φ
  suffices (ComplexEmbedding.conjugate φ).toRatAlgHom =
      (φ.comp σ.toRingEquiv.toRingHom).toRatAlgHom from congrArg AlgHom.toRingHom this
  apply IntermediateField.adjoin_algHom_ext ℚ
  intro z hz
  let x : K := ⟨z, subset_adjoin ℚ (f.rootSet ℂ) hz⟩
  obtain ⟨q, hq⟩ := h z hz
  exact conj_on_generator hσ x q (fun ψ => hq ψ x rfl) φ

private theorem cm_auxiliary {q n : ℕ} (hn : 2 < n) {α : ℂ} (hα : IsWeilQNumber q α) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsCMField L)
      (σ : L →+* ℂ) (x ζ : L), σ x = α ∧ IsPrimitiveRoot ζ n := by
  have hn' : 0 < n := by omega
  have : NeZero n := ⟨hn'.ne'⟩
  let f := minpoly ℚ α * (X ^ n - 1)
  have hf : f ≠ 0 := mul_ne_zero (minpoly.ne_zero hα.2.1)
    (by simpa using X_pow_sub_C_ne_zero hn' (1 : ℚ))
  let K := adjoin ℚ (f.rootSet ℂ)
  have : IsSplittingField ℚ K f := IntermediateField.adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ K := IsSplittingField.finiteDimensional K f
  have : NumberField K := NumberField.of_module_finite ℚ K
  have hmem : α ∈ K := subset_adjoin ℚ (f.rootSet ℂ) <|
    mem_rootSet.mpr ⟨hf, by simp [f, minpoly.aeval]⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z n := ⟨_, Complex.isPrimitiveRoot_exp n hn'.ne'⟩
  have hzmem : z ∈ K := subset_adjoin ℚ (f.rootSet ℂ) <|
    mem_rootSet.mpr ⟨hf, by simp [f, hz.pow_eq_one]⟩
  let ζ : K := ⟨z, hzmem⟩
  have hζ : IsPrimitiveRoot ζ n := IsPrimitiveRoot.of_map_of_injective
    (f := K.val) hz K.val.injective
  have : IsCyclotomicExtension {n} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsTotallyComplex ℚ⟮ζ⟯ := IsCyclotomicExtension.Rat.isTotallyComplex ℚ⟮ζ⟯ hn
  have : IsTotallyComplex K := isTotallyComplex_of_algebra ℚ⟮ζ⟯ K
  refine ⟨K, inferInstance, inferInstance, cm_of_root_norms f ?_, K.val.toRingHom,
    ⟨α, hmem⟩, ζ, rfl, hζ⟩
  intro y hy
  have he := (mem_rootSet.mp hy).2
  unfold f at he
  rw [map_mul, mul_eq_zero] at he
  rcases he with hw | hu
  · refine ⟨q, fun ψ x hx => normSq_weil_root hα ?_⟩
    have he' : aeval x (minpoly ℚ α) = 0 := by
      apply K.val.injective
      change K.val (aeval x (minpoly ℚ α)) = K.val 0
      rw [← aeval_algHom_apply K.val, map_zero]
      change aeval (x : ℂ) _ = 0
      rwa [hx]
    change aeval (ψ.toRatAlgHom x) _ = 0
    rw [aeval_algHom_apply, he', map_zero]
  · have hy' : y ^ n = 1 := by simpa [sub_eq_zero] using hu
    refine ⟨1, fun ψ x hx => ?_⟩
    have he' : x ^ n = 1 := by
      apply K.val.injective
      rw [map_pow, map_one]
      change (x : ℂ) ^ n = 1
      rwa [hx]
    have hψ : ψ x ^ n = 1 := by rw [← map_pow, he', map_one]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_eq_one_of_pow_eq_one hψ hn'.ne']
    simp

/-- The cyclotomic factor controls the residue degrees simultaneously at every prime over `p`. -/
theorem weilCMField : WeilCMFieldStatement := by
  intro p a hp ha α hα
  have h : 2 < p ^ (3 * a) - 1 := by
    have h8 : 2 ^ 3 ≤ p ^ (3 * a) := Nat.pow_le_pow_left hp.out.two_le 3 |>.trans
      (Nat.pow_le_pow_right hp.out.pos (by omega))
    omega
  obtain ⟨L, _, _, _, σ, x, ζ, hx, hζ⟩ := cm_auxiliary h hα
  exact ⟨L, inferInstance, inferInstance, inferInstance, σ, x, hx,
    fun w hw => dvd_trans (dvd_mul_left a 3) (residueDegree (by omega) hζ w hw)⟩

end Langlands.AbelianVariety
