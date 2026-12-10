import Langlands.Geometry.EtaleSmoothProperPurityInputs
import Langlands.Algebra.AdicFiniteGeneration

/-!
# Coefficient presentations of complete discrete valuation rings

Let `𝒪` be a complete discrete valuation ring of characteristic zero whose residue field is finite
of characteristic `ℓ`, and let `K` be its fraction field. This module constructs a
`CoefficientPresentation ℓ 𝒪 K` (module `Langlands.Geometry.LambdaAdicRealization`): a finite
extension `E` of `ℚ_ℓ` inside `ℚ̄_ℓ = PadicAlgCl ℓ`, a field isomorphism `K ≃+* E`, and a ring
isomorphism of `𝒪` with the ring of integers `PadicAlgCl.integers ℓ E` compatible with it. This
proves `CoefficientPresentationExistenceStatement` (module
`Langlands.Geometry.EtaleSmoothProperPurityInputs`).

The construction:

1. `padicIntHom`: as `ℓ` lies in the maximal ideal `𝔪`, the maps `ℤ_ℓ → ℤ/ℓⁿ → 𝒪/𝔪ⁿ` are
   compatible, and completeness of `𝒪` gives a ring homomorphism `ℤ_ℓ → 𝒪`. It is injective
   because `𝒪` has characteristic zero.
2. `padicIntHom_finite`: `𝒪` is a finitely generated `ℤ_ℓ`-module, by the complete form of
   Nakayama's lemma (`Langlands.Algebra.finite_of_padicInt_of_addEquiv`): `𝒪` is `𝔪`-adically
   separated and `𝒪/ℓ𝒪 = 𝒪/𝔪ᵉ` is finite.
3. `finiteDimensional`: `K` is a finite extension of `ℚ_ℓ`, spanned by the image of `𝒪`, since
   every nonzero element of `𝒪` divides a power of `ℓ`.
4. `exists_coefficientPresentation`: an embedding `σ : K → ℚ̄_ℓ` over `ℚ_ℓ` (`IsAlgClosed.lift`)
   has a finite image `E`. Elements of `𝒪` are integral over `ℤ_ℓ`, so their images have absolute
   value at most `1`. Conversely, if `z ∈ K` lies outside `𝒪`, then `z⁻¹` lies in `𝔪`, a power
   of `z⁻¹` is a multiple of `ℓ`, and `σ z` has absolute value greater than `1`. So `σ` maps `𝒪`
   onto the ring of integers of `E`.
-/

noncomputable section

namespace Langlands.Geometry.CoefficientPresentationExistence

open IsLocalRing

universe u

variable {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  {ℓ : ℕ} [hℓp : Fact ℓ.Prime]

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] in
/-- The prime `ℓ` is nonzero in a ring of characteristic zero. -/
theorem natCast_ne_zero [CharZero 𝒪] : (ℓ : 𝒪) ≠ 0 :=
  Nat.cast_ne_zero.mpr hℓp.out.ne_zero

section Arithmetic

variable (hℓ : ℓ = ringChar (ResidueField 𝒪))
include hℓ

omit hℓp in
/-- The residue characteristic `ℓ` lies in the maximal ideal. -/
theorem natCast_mem_maximalIdeal : (ℓ : 𝒪) ∈ maximalIdeal 𝒪 := by
  rw [← residue_eq_zero_iff, map_natCast, hℓ]
  exact ringChar.Nat.cast_ringChar

variable [CharZero 𝒪]

/-- In the discrete valuation ring `𝒪`, the prime `ℓ` is associated to `ϖ ^ e` with `e ≠ 0`. -/
theorem exists_associated_pow {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    ∃ e : ℕ, e ≠ 0 ∧ Associated (ℓ : 𝒪) (ϖ ^ e) := by
  obtain ⟨e, he⟩ :=
    IsDiscreteValuationRing.associated_pow_irreducible (natCast_ne_zero (𝒪 := 𝒪) (ℓ := ℓ)) hϖ
  refine ⟨e, fun h0 => ?_, he⟩
  rw [h0, pow_zero] at he
  exact (mem_maximalIdeal _).mp (natCast_mem_maximalIdeal hℓ) (he.isUnit_iff.mpr isUnit_one)

/-- Every nonzero element of `𝒪` divides a power of `ℓ`. -/
theorem dvd_pow_of_ne_zero {b : 𝒪} (hb : b ≠ 0) : ∃ n : ℕ, b ∣ (ℓ : 𝒪) ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨e, he0, he⟩ := exists_associated_pow hℓ hϖ
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb hϖ
  refine ⟨k, hk.dvd.trans ?_⟩
  rw [(he.pow_pow (n := k)).dvd_iff_dvd_right, ← pow_mul]
  exact pow_dvd_pow ϖ (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero he0))

/-- Some nonzero power of an element of the maximal ideal is a multiple of `ℓ`. -/
theorem exists_pow_dvd_of_mem_maximalIdeal {m : 𝒪} (hm : m ∈ maximalIdeal 𝒪) :
    ∃ e : ℕ, e ≠ 0 ∧ (ℓ : 𝒪) ∣ m ^ e := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨e, he0, he⟩ := exists_associated_pow hℓ hϖ
  refine ⟨e, he0, ?_⟩
  rw [he.dvd_iff_dvd_left]
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
  exact pow_dvd_pow_of_dvd hm e

end Arithmetic

section PadicInt

variable (hℓ : ℓ = ringChar (ResidueField 𝒪))

omit hℓp in
include hℓ in
/-- The characteristic of `𝒪 / 𝔪 ^ n` divides `ℓ ^ n`. -/
theorem ringChar_quotient_dvd (n : ℕ) :
    ringChar (𝒪 ⧸ maximalIdeal 𝒪 ^ n) ∣ ℓ ^ n := by
  apply ringChar.dvd
  rw [Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk _), ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (natCast_mem_maximalIdeal hℓ) n

/-- The reduction `ℤ_ℓ → 𝒪 / 𝔪 ^ n`, through `ℤ / ℓ ^ n`. -/
def padicIntToQuotient (n : ℕ) : ℤ_[ℓ] →+* 𝒪 ⧸ maximalIdeal 𝒪 ^ n :=
  (ZMod.castHom (ringChar_quotient_dvd hℓ n) (𝒪 ⧸ maximalIdeal 𝒪 ^ n)).comp
    (PadicInt.toZModPow n)

/-- The reductions `ℤ_ℓ → 𝒪 / 𝔪 ^ n` are compatible with the projections
`𝒪 / 𝔪 ^ n → 𝒪 / 𝔪 ^ m`. -/
theorem padicIntToQuotient_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal 𝒪) hle).comp (padicIntToQuotient hℓ n) =
      padicIntToQuotient hℓ m := by
  rw [padicIntToQuotient, padicIntToQuotient, ← RingHom.comp_assoc,
    ← PadicInt.zmod_cast_comp_toZModPow m n hle, ← RingHom.comp_assoc]
  congr 1
  exact Subsingleton.elim _ _

variable [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

/-- The ring homomorphism `ℤ_ℓ → 𝒪`: the limit of the reductions `ℤ_ℓ → 𝒪 / 𝔪 ^ n`. -/
def padicIntHom : ℤ_[ℓ] →+* 𝒪 :=
  IsAdicComplete.liftRingHom (maximalIdeal 𝒪) (padicIntToQuotient hℓ)
    (fun hle => padicIntToQuotient_compat hℓ hle)

variable [CharZero 𝒪]

/-- `ℤ_ℓ → 𝒪` is injective: a nonzero `ℓ`-adic integer is a unit times a power of `ℓ`, and `ℓ`
is not a zero divisor in `𝒪`. -/
theorem padicIntHom_injective : Function.Injective (padicIntHom hℓ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  rw [PadicInt.unitCoeff_spec hx0, map_mul, map_pow, map_natCast] at hx
  have hu : IsUnit (padicIntHom hℓ (PadicInt.unitCoeff hx0 : ℤ_[ℓ])) :=
    (PadicInt.unitCoeff hx0).isUnit.map (padicIntHom hℓ)
  have h2 : ((ℓ : 𝒪)) ^ x.valuation = 0 := hu.mul_right_eq_zero.mp hx
  exact natCast_ne_zero (𝒪 := 𝒪) (ℓ := ℓ) (pow_eq_zero_iff'.mp h2).1

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
include hℓ in
/-- `𝒪 / ℓ𝒪` is finite: `ℓ𝒪 = 𝔪 ^ e`. -/
theorem finite_quotient_span [Finite (ResidueField 𝒪)] :
    Finite (𝒪 ⧸ Ideal.span {(ℓ : 𝒪)}) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨e, -, he⟩ := exists_associated_pow hℓ hϖ
  refine IsLocalRing.finite_quotient_iff.mpr ⟨e, ?_⟩
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton.mpr he]

/-- `𝒪` is a finitely generated `ℤ_ℓ`-module (complete Nakayama). -/
theorem padicIntHom_finite [Finite (ResidueField 𝒪)] : (padicIntHom hℓ).Finite := by
  let := (padicIntHom hℓ).toAlgebra
  refine Langlands.Algebra.finite_of_padicInt_of_addEquiv ℓ (RingHom.id ℤ_[ℓ])
    (AddEquiv.refl 𝒪) ?_ ?_
  · intro x hx
    refine IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal 𝒪) 𝒪) x fun n => ?_
    obtain ⟨y, hy⟩ := hx n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, hy, zsmul_eq_mul, Int.cast_pow,
      Int.cast_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (natCast_mem_maximalIdeal hℓ) n)
  · have := finite_quotient_span hℓ
    refine Langlands.Algebra.exists_finite_cover_of_ker (ℓ : ℤ)
      (Ideal.Quotient.mk (Ideal.span {(ℓ : 𝒪)})).toAddMonoidHom fun x hx => ?_
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    exact ⟨z, by rw [← hz, zsmul_eq_mul, Int.cast_natCast, mul_comm]⟩

end PadicInt

section Valuation

open Polynomial

variable (E : Type*) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]

/-- The image in `E` of an `ℓ`-adic integer has valuation at most `1`. -/
theorem valuationOfAlgebra_padicInt_le_one (c : ℤ_[ℓ]) :
    PadicAlgCl.valuationOfAlgebra ℓ E (algebraMap ℚ_[ℓ] E (algebraMap ℤ_[ℓ] ℚ_[ℓ] c)) ≤ 1 := by
  rw [PadicAlgCl.valuationOfAlgebra_algebraMap, ← NNReal.coe_le_coe, coe_nnnorm,
    NNReal.coe_one]
  exact PadicInt.norm_le_one c

/-- A root in `E` of a monic polynomial over `ℤ_ℓ` has valuation at most `1`. -/
theorem valuationOfAlgebra_le_one_of_eval₂ {y : E} {p : ℤ_[ℓ][X]} (hp : p.Monic)
    (h : p.eval₂ ((algebraMap ℚ_[ℓ] E).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])) y = 0) :
    PadicAlgCl.valuationOfAlgebra ℓ E y ≤ 1 := by
  set v := PadicAlgCl.valuationOfAlgebra ℓ E
  by_cases hn : p.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have hc : c = 1 := by rwa [Polynomial.Monic, Polynomial.leadingCoeff_C] at hp
    simp [hc] at h
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one,
    one_mul, add_eq_zero_iff_eq_neg] at h
  apply_fun v at h
  simp only [Valuation.map_neg, map_pow] at h
  contrapose! h
  refine ne_of_lt (v.map_sum_lt ?_ ?_)
  · simp [hn, (h.trans' zero_lt_one).ne']
  · simp only [Finset.mem_range, map_mul, map_pow]
    intro _ hi
    exact mul_lt_of_le_one_of_lt (valuationOfAlgebra_padicInt_le_one E _) <|
      pow_lt_pow_right₀ h hi

end Valuation

section Field

variable [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [CharZero 𝒪] (hℓ : ℓ = ringChar (ResidueField 𝒪))
  (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]

/-- The field homomorphism `ℚ_ℓ → K` extending `ℤ_ℓ → 𝒪 → K`. -/
def padicToField : ℚ_[ℓ] →+* K :=
  IsFractionRing.lift (g := (algebraMap 𝒪 K).comp (padicIntHom hℓ))
    (by exact (IsFractionRing.injective 𝒪 K).comp (padicIntHom_injective hℓ))

/-- `ℚ_ℓ → K` restricts to `ℤ_ℓ → 𝒪 → K` on `ℤ_ℓ`. -/
theorem padicToField_algebraMap (c : ℤ_[ℓ]) :
    padicToField hℓ K (algebraMap ℤ_[ℓ] ℚ_[ℓ] c) = algebraMap 𝒪 K (padicIntHom hℓ c) :=
  IsFractionRing.lift_algebraMap _ c

/-- `K` is a finite extension of `ℚ_ℓ`: it is spanned by the image of `𝒪`, since every nonzero
element of `𝒪` divides a power of `ℓ`. -/
theorem finiteDimensional [Finite (ResidueField 𝒪)] :
    letI := (padicToField hℓ K).toAlgebra
    FiniteDimensional ℚ_[ℓ] K := by
  classical
  let := (padicToField hℓ K).toAlgebra
  let := (padicIntHom hℓ).toAlgebra
  have hfin : Module.Finite ℤ_[ℓ] 𝒪 := padicIntHom_finite hℓ
  obtain ⟨s, hs⟩ := hfin.fg_top
  refine ⟨⟨s.image (algebraMap 𝒪 K), eq_top_iff.mpr fun x _ => ?_⟩⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝒪) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨n, c, hc⟩ := dvd_pow_of_ne_zero hℓ hb0
  have hmem : algebraMap 𝒪 K (a * c) ∈
      Submodule.span ℚ_[ℓ] (↑(s.image (algebraMap 𝒪 K)) : Set K) := by
    have hac : a * c ∈ Submodule.span ℤ_[ℓ] (s : Set 𝒪) := hs ▸ Submodule.mem_top
    generalize a * c = z at hac
    induction hac using Submodule.span_induction with
    | mem y hy =>
      exact Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)))
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r y _ hy =>
      have := Submodule.smul_mem _ (algebraMap ℤ_[ℓ] ℚ_[ℓ] r) hy
      rwa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, padicToField_algebraMap,
        ← map_mul, ← RingHom.algebraMap_toAlgebra (padicIntHom hℓ), ← Algebra.smul_def] at this
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact pow_ne_zero n (natCast_ne_zero (𝒪 := 𝒪) (ℓ := ℓ)) hc
  have hK : algebraMap 𝒪 K a / algebraMap 𝒪 K b =
      ((ℓ : ℚ_[ℓ]) ^ n)⁻¹ • algebraMap 𝒪 K (a * c) := by
    have hc' : algebraMap 𝒪 K b * algebraMap 𝒪 K c = (ℓ : K) ^ n := by
      rw [← map_mul, ← hc, map_pow, map_natCast]
    have hbK : algebraMap 𝒪 K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective 𝒪 K)).mpr hb0
    have hcK : algebraMap 𝒪 K c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective 𝒪 K)).mpr hc0
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_inv₀, map_pow, map_natCast, ← hc',
      map_mul]
    field_simp
  rw [hK]
  exact Submodule.smul_mem _ _ hmem

include hℓ in
/-- A complete discrete valuation ring of characteristic zero with finite residue field of
characteristic `ℓ` has a coefficient presentation: an embedding `σ` of its fraction field `K` into
`ℚ̄_ℓ` over `ℚ_ℓ`, onto a finite extension `E` of `ℚ_ℓ`, under which `𝒪` becomes the ring of
integers of `E`. -/
theorem exists_coefficientPresentation [Finite (ResidueField 𝒪)] :
    Nonempty (LambdaAdicRealization.CoefficientPresentation ℓ 𝒪 K) := by
  let := (padicToField hℓ K).toAlgebra
  have := finiteDimensional hℓ K
  have : Algebra.IsAlgebraic ℚ_[ℓ] K := Algebra.IsAlgebraic.of_finite ℚ_[ℓ] K
  let σ : K →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := IsAlgClosed.lift
  let E := σ.fieldRange
  let eK : K ≃ₐ[ℚ_[ℓ]] E := AlgEquiv.ofInjectiveField σ
  have : FiniteDimensional ℚ_[ℓ] E := LinearEquiv.finiteDimensional eK.toLinearEquiv
  let v := PadicAlgCl.valuationOfAlgebra ℓ E
  let G : 𝒪 →+* E := eK.toRingHom.comp (algebraMap 𝒪 K)
  have hG : G.comp (padicIntHom hℓ) = (algebraMap ℚ_[ℓ] E).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ]) := by
    refine RingHom.ext fun c => ?_
    show eK (algebraMap 𝒪 K (padicIntHom hℓ c)) = _
    rw [← padicToField_algebraMap]
    exact eK.commutes _
  have hle : ∀ a : 𝒪, v (G a) ≤ 1 := by
    intro a
    obtain ⟨p, hp, hpa⟩ := RingHom.IsIntegral.of_finite (padicIntHom_finite hℓ) a
    refine valuationOfAlgebra_le_one_of_eval₂ E hp ?_
    rw [← hG, ← Polynomial.hom_eval₂, hpa, map_zero]
  have hGinj : Function.Injective G :=
    eK.injective.comp (IsFractionRing.injective 𝒪 K)
  let ψ : 𝒪 →+* PadicAlgCl.integers ℓ E := G.codRestrict (PadicAlgCl.integers ℓ E) hle
  have hψinj : Function.Injective ψ := fun a b h => hGinj (congrArg Subtype.val h)
  have hψsurj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := eK.surjective y
    suffices h : ∃ a : 𝒪, algebraMap 𝒪 K a = z by
      obtain ⟨a, rfl⟩ := h
      exact ⟨a, rfl⟩
    rcases ValuationRing.isInteger_or_isInteger 𝒪 z with h | ⟨m, hm⟩
    · exact h
    by_cases hz : z = 0
    · exact ⟨0, by rw [hz, map_zero]⟩
    by_cases hmu : IsUnit m
    · refine ⟨↑hmu.unit⁻¹, ?_⟩
      rw [map_units_inv, IsUnit.unit_spec, hm, inv_inv]
    exfalso
    obtain ⟨e, -, c, hc⟩ :=
      exists_pow_dvd_of_mem_maximalIdeal hℓ ((mem_maximalIdeal m).mpr hmu)
    have h1 : v (G m) * v (eK z) = 1 := by
      have h0 : G m * eK z = 1 := by
        show eK (algebraMap 𝒪 K m) * eK z = 1
        rw [hm, ← map_mul, inv_mul_cancel₀ hz, map_one]
      rw [← map_mul, h0, map_one]
    have h2 : v (G m) ^ e = v (ℓ : E) * v (G c) := by
      rw [← map_pow, ← map_pow, hc, map_mul, map_mul, map_natCast]
    have h3 : v (ℓ : E) < 1 := by
      rw [← map_natCast (algebraMap ℚ_[ℓ] E), PadicAlgCl.valuationOfAlgebra_algebraMap,
        ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
      exact Padic.norm_p_lt_one
    have hy' : v (eK z) ≤ 1 := hy
    have h4 : 1 ≤ v (G m) := by
      by_contra h
      have h5 := (mul_le_of_le_one_right zero_le hy').trans_lt (not_le.mp h)
      rw [h1] at h5
      exact lt_irrefl _ h5
    have h6 : 1 ≤ v (G m) ^ e := one_le_pow₀ h4
    rw [h2] at h6
    exact absurd h6 (not_le.mpr ((mul_le_of_le_one_right zero_le (hle c)).trans_lt h3))
  exact ⟨{ stage := ⟨E, inferInstance⟩
           integerEquiv := RingEquiv.ofBijective ψ ⟨hψinj, hψsurj⟩
           fieldEquiv := eK.toRingEquiv
           commutes := by ext a; rfl }⟩

end Field

end Langlands.Geometry.CoefficientPresentationExistence

namespace Langlands.Geometry.EtaleSmoothProperPurity

/-- A complete discrete valuation ring of characteristic zero with finite residue field of
characteristic `ℓ`, with fraction field `K`, has a coefficient presentation in `ℚ̄_ℓ`. -/
theorem coefficientPresentationExistence : CoefficientPresentationExistenceStatement.{u} := by
  intro 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ hℓ
  exact CoefficientPresentationExistence.exists_coefficientPresentation hℓ K

end Langlands.Geometry.EtaleSmoothProperPurity
