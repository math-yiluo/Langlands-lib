import Langlands.Covering.KazhdanPatterson.KPJacquetStarFormulaStatement
import Langlands.Covering.KazhdanPatterson.KPStarSignScalarLawProof
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.BaseChange.GeneralLinearConjugationInduction
import Langlands.Representation.Classification.ConstituentRelations

/-! # Cancellation of the root sum on regular powers -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open JacquetLanglands (IsRegularSemisimple HasCharacterValue)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

section Character

variable {τ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear r F)}

private local instance : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
private local instance : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
private local instance : TotallyDisconnectedSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r

theorem kpLinearCharacter_eq {t : GeneralLinear r F} {a : ℂ}
    {hτ : IsAdmissible τ.representation} (ha : HasCharacterValue τ.representation hτ t a) :
    kpLinearCharacter τ t = a := by
  have h : ∃ b : ℂ, ∃ h' : IsAdmissible τ.representation, HasCharacterValue τ.representation h' t b :=
    ⟨a, hτ, ha⟩
  unfold kpLinearCharacter
  rw [dite_eq_left h]
  exact h.choose_spec.choose_spec.unique ha

theorem kpLinearCharacter_scalar_mul {χ : Fˣ →* ℂˣ}
    (hχ : HasScalarCharacter τ.representation scalar χ) (z : Fˣ) (t : GeneralLinear r F) :
    kpLinearCharacter τ (scalar z * t) = (χ z : ℂ) * kpLinearCharacter τ t := by
  by_cases h : ∃ a : ℂ, ∃ hτ : IsAdmissible τ.representation, HasCharacterValue τ.representation hτ t a
  · obtain ⟨a, hτ, ha⟩ := h
    rw [kpLinearCharacter_eq ha, kpLinearCharacter_eq
      (BaseChange.hasCharacterValue_mul_left_of_scalar ha (hχ z))]
  have h' : ¬∃ b : ℂ, ∃ hτ : IsAdmissible τ.representation,
      HasCharacterValue τ.representation hτ (scalar z * t) b := by
    rintro ⟨b, hτ, hb⟩
    have ht := BaseChange.hasCharacterValue_mul_left_of_scalar hb (hχ z⁻¹)
    rw [map_inv, inv_mul_cancel_left] at ht
    exact h ⟨_, hτ, ht⟩
  unfold kpLinearCharacter
  rw [dite_eq_right h', dite_eq_right h, mul_zero]

end Character

variable [CharZero F] [NeZero n]

/-- The diagonal law and scalar sign formula give invariance under scalar
roots of unity anywhere the power is regular semisimple. -/
theorem kpStar_scalar_root (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hdiag : ∀ t u : Fin r → Fˣ, (K.pointwiseMul (determinantTwist H c))
      (GeneralLinear.Iwasawa.diagonalUnits t, GeneralLinear.Iwasawa.diagonalUnits u) = torusPairing H c t u)
    (t : GeneralLinear r F) (ht : IsRegularSemisimple (t ^ n)) (z : rootsOfUnity n F) :
    kpTwistedStarMap hn K H c (scalar z.val * t) = kpTwistedStarMap hn K H c t := by
  have h : kpTwistedStarMap hn K H c (scalar z.val * t) =
      scalarPowerLift (K.pointwiseMul (determinantTwist H c)) n z.val * kpTwistedStarMap hn K H c t := by
    rcases Nat.even_or_odd n with he | ho
    · exact kpTwistedStarMap_scalar_mul_of_even hn he hζ K H c hA hH
        (kpHilbertPairing_skew hζ H hH) hdiag z.val t (kpStarSignScalarLaw_of_regular_pow t he ht z.val)
    · exact kpTwistedStarMap_scalar_mul_of_odd hn ho K H c hA hdiag z.val t
  rw [h, scalarPowerLift, show z.val ^ n = 1 from z.property, map_one]
  exact one_mul _

/-- Nonvanishing of a root sum on a regular power forces the scalar
character to kill all `n`-th roots of unity. -/
def KPLinearRootTraceCancellation : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (r : ℕ)
      (τ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear r F)) (χ : Fˣ →* ℂˣ),
      HasScalarCharacter τ.representation scalar χ →
      ∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) →
      kpLinearRootTrace hn (K r) H c ε τ x ≠ 0 → ∀ z : rootsOfUnity n F, χ z = 1

theorem kpLinearRootTraceCancellation : KPLinearRootTraceCancellation := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K ε r τ χ hχ x hx hne z
  let f (t : GeneralLinear r F) := (kpWeylDiscriminantFactor t : ℂ) * kpLinearCharacter τ t *
    (ε.val (kpTwistedStarLiftRatio hn (K r) H c x t) : ℂ)
  let g (t : GeneralLinear r F) := ∑ᶠ (_ : t ^ n = x ^ n), f t
  have hg : (∑ᶠ t, g t) ≠ 0 := (mul_ne_zero_iff.mp hne).2
  have hgt (t : GeneralLinear r F) : g (scalar z.val * t) = (χ z : ℂ) * g t := by
    have hpow : (scalar z.val * t) ^ n = t ^ n := by
      have hcom : Commute (scalar z.val) t := Matrix.GeneralLinearGroup.scalar_commute _ _
      rw [hcom.mul_pow, ← map_pow, show z.val ^ n = 1 from z.property, map_one, one_mul]
    unfold g
    classical
    rw [hpow, finsum_eq_if, finsum_eq_if]
    split_ifs with ht
    swap
    · exact (mul_zero _).symm
    have hs := kpStar_scalar_root hζ hn hA (K r) H c hH
      (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ r) t (by rw [ht]; exact hx) z
    unfold f kpWeylDiscriminantFactor kpTwistedStarLiftRatio
    rw [hs, BaseChange.weylDiscriminant_scalar_mul, kpLinearCharacter_scalar_mul hχ]
    ring
  have he : (χ z : ℂ) * (∑ᶠ t, g t) = (∑ᶠ t, g t) := by
    rw [mul_finsum]
    exact (finsum_congr fun t => (hgt t).symm).trans (finsum_comp_equiv (f := g) (Equiv.mulLeft (scalar z.val)))
  exact Units.ext (mul_right_cancel₀ hg (he.trans (one_mul _).symm))

end Langlands.KazhdanPatterson
