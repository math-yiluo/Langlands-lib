import Langlands.Shimura.Unitary.PadicUnitaryIntegralCoset
import Langlands.Shimura.Unitary.KottwitzFixedPlaceNorm
import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Conjugation differences at unramified fixed places and the unitary coset condition

At a prime of a CM field `K` that is unramified over the totally real subfield `E`, complex
conjugation is not in the inertia group, so some integer `x` has `x - x̄` outside the prime. At a
conjugation-fixed place `w` this gives an integral `a ∈ O_w` with `a - ā` a unit
(`HasFixedPlaceUnitDifference`, for every fixed place above `p`). Consequently the
unitary integral coset condition of `PadicUnitaryIntegralCoset` holds at every rational prime `p`
unramified in `K`, for involutions preserving the integral order. See
`PadicUnitaryUnramifiedCoset.md`.
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global.AdelicFunctoriality

variable {E K : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K] [Algebra.IsQuadraticExtension E K]

/-- At a prime `Q` of `𝓞 K` with ramification index `1` over `𝓞 E`, some integer `x` has
`x - x̄ ∉ Q`: complex conjugation is not in the inertia group of `Q`. -/
theorem exists_sub_integerConjugation_not_mem (Q : HeightOneSpectrum (𝓞 K))
    (he : Q.asIdeal.ramificationIdx (𝓞 E) = 1) :
    ∃ x : 𝓞 K, x - integerConjugation E K x ∉ Q.asIdeal := by
  by_contra! h
  let P : Ideal (𝓞 E) := Q.asIdeal.under (𝓞 E)
  have : Q.asIdeal.LiesOver P := ⟨rfl⟩
  have hcard := Ideal.card_inertia_eq_ramificationIdxIn (G := K ≃ₐ[E] K) P Q.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx P Q.asIdeal (K ≃ₐ[E] K), he] at hcard
  have hmem : cmConjugation E K ∈ Q.asIdeal.inertia (K ≃ₐ[E] K) := by
    rw [Ideal.mem_inertia]
    intro x
    have hx : cmConjugation E K • x = integerConjugation E K x := by
      ext
      rfl
    rw [hx, ← neg_sub]
    exact Q.asIdeal.neg_mem (h x)
  rw [Subgroup.eq_bot_of_card_eq _ hcard, Subgroup.mem_bot] at hmem
  exact cmConjugation_ne_one E K hmem

variable {p : HeightOneSpectrum (𝓞 ℚ)}

/-- At a conjugation-fixed place `q` with ramification index `1` over `𝓞 E`, some integral
`a ∈ O_q` has `a - ā` a unit of `O_q`. -/
theorem exists_fixedPlace_sub_conj_unit (q : FinitePlacesAbove K p)
    (e : placeConj (E := E) p q = q) (he : q.1.asIdeal.ramificationIdx (𝓞 E) = 1) :
    ∃ a ∈ q.1.adicCompletionIntegers K, ∃ b ∈ q.1.adicCompletionIntegers K,
      (a - completedConjTo q q e a) * b = 1 := by
  obtain ⟨x, hx⟩ := exists_sub_integerConjugation_not_mem q.1 he
  let y : 𝓞 K := x - integerConjugation E K x
  have hval (z : 𝓞 K) : (Valued.v (algebraMap K (q.1.adicCompletion K) (algebraMap (𝓞 K) K z)) :
      WithZero (Multiplicative ℤ)) = q.1.intValuation z := by
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply, valuedAdicCompletion_eq_valuation', valuation_of_algebraMap]
  have hy : (Valued.v (algebraMap K (q.1.adicCompletion K) (algebraMap (𝓞 K) K y)) :
      WithZero (Multiplicative ℤ)) = 1 := by
    rw [hval, intValuation_eq_one_iff_mem_primeCompl]
    exact hx
  let a := algebraMap K (q.1.adicCompletion K) (algebraMap (𝓞 K) K x)
  have hdiff : a - completedConjTo q q e a =
      algebraMap K (q.1.adicCompletion K) (algebraMap (𝓞 K) K y) := by
    simp only [a, y, completedConjTo_algebraMap, map_sub]
    rfl
  have hne : a - completedConjTo q q e a ≠ 0 := by
    intro h0
    rw [hdiff] at h0
    rw [h0, map_zero] at hy
    exact zero_ne_one hy
  refine ⟨a, ?_, (a - completedConjTo q q e a)⁻¹, ?_, mul_inv_cancel₀ hne⟩
  · rw [mem_adicCompletionIntegers, hval]
    exact intValuation_le_one _ _
  · rw [mem_adicCompletionIntegers, map_inv₀, hdiff, hy, inv_one]

variable (E K) in
/-- Every conjugation-fixed place `q` of `K` above `p` carries an integral `a ∈ O_q` with
`a - ā` a unit of `O_q`. -/
def HasFixedPlaceUnitDifference (p : HeightOneSpectrum (𝓞 ℚ)) : Prop :=
  ∀ (q : FinitePlacesAbove K p) (e : placeConj (E := E) p q = q),
    ∃ a ∈ q.1.adicCompletionIntegers K, ∃ b ∈ q.1.adicCompletionIntegers K,
      (a - completedConjTo q q e a) * b = 1

/-- If `K` is unramified at `p`, every conjugation-fixed place above `p` carries an integral
`a` with `a - ā` a unit. -/
theorem hasFixedPlaceUnitDifference_of_isUnramifiedAt (hunr : IsUnramifiedAt p K) :
    HasFixedPlaceUnitDifference E K p :=
  fun q e => exists_fixedPlace_sub_conj_unit q e (ramificationIdx_under_eq_one (E := E) q (hunr q))

namespace PadicCharts

open Langlands.TraceFormula

variable {p : ℕ} [Fact p.Prime] {A : Type*}
  [Ring A] [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (σ : SecondKindInvolution E K A)
  (φ : PlaceCharts K A (rationalPrimePlace p) n)

local notation "v" => rationalPrimePlace p
local notation "M" => MatrixProduct K v n
local notation "ρ" => padicMatrixInvolution σ φ

/-- **The integral coset condition on the `p`-adic unitary group at an unramified prime.** If `K`
is unramified at `p` and the transported involution preserves the integral order, then for
`γ ∈ U` integral regular at every place above `p`, every `x ∈ U` with `x⁻¹ γ x` an integral
unit is `c k` with `c ∈ U_γ` and `k ∈ U` an integral unit. -/
theorem isTwistedCosetCondition_padicUnitary_integral_of_isUnramifiedAt
    (hunr : IsUnramifiedAt v K)
    (hstable : ∀ X ∈ integralMatrixOrder p K n, ρ X ∈ integralMatrixOrder p K n)
    {γ : (ρ).unitary} (hγ : IsIntegralRegular (γ : Mˣ)) :
    IsTwistedCosetCondition (MonoidHom.id (ρ).unitary) γ
      (((integralMatrixUnits p K n).comap (ρ).unitary.subtype : Subgroup (ρ).unitary) :
        Set (ρ).unitary) :=
  isTwistedCosetCondition_padicUnitary_integral σ φ hstable
    (hasFixedPlaceUnitDifference_of_isUnramifiedAt hunr) hγ

end PadicCharts

end Langlands.Shimura.KottwitzUnramified
