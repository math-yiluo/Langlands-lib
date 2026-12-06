import Langlands.FieldTheory.HenselianGaloisValuationComparison
import Langlands.Geometry.Building.HenselianNormalizedTower

/-! # Common valuation normalization in a descent square -/

noncomputable section

universe u

open Langlands.FieldTheory

namespace Langlands.Geometry.Building

variable {k F E : Type u} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring)

/-- In a tower through a finite Galois field, a common integer valuation is a
positive power of the normalized intermediate valuation. Its exponent times
the intermediate ramification index gives the exponent over the base. -/
theorem exists_power_of_henselianExtensionValuation
    [FiniteDimensional k F] [IsGalois k F]
    (w : Valuation E (WithZero (Multiplicative ℤ))) {r : ℕ} (hr : 0 < r)
    (hw : ∀ x : k, w (algebraMap k E x) = v x ^ r) :
    ∃ n : ℕ, 0 < n ∧
      (∀ y : F, w (algebraMap F E y) = (henselianExtensionValuation hv hH F y) ^ n) ∧
      r = n * henselianRamificationIndex hv hH F := by
  have h₁ : ((w.comap (algebraMap F E)).comap (algebraMap k F)).IsEquiv v :=
    integerValuation_isEquiv_of_pow v _ hr fun x => by
      change w (algebraMap F E (algebraMap k F x)) = _
      rw [← IsScalarTower.algebraMap_apply, hw]
  have h₂ : ((henselianExtensionValuation hv hH F).comap (algebraMap k F)).IsEquiv v :=
    integerValuation_isEquiv_of_pow v _ (henselianRamificationIndex_spec hv hH F).1
      (henselianExtensionValuation_algebraMap hv hH F)
  have he := integerValuation_isEquiv_of_comap_isEquiv v hv hH _ _ h₁ h₂
  obtain ⟨n, hn, hpow⟩ := integerValuation_exists_pos_pow_of_isEquiv
    (henselianExtensionValuation hv hH F) (w.comap (algebraMap F E))
    (henselianExtensionValuation_surjective hv hH F) he
  change ∀ y : F, w (algebraMap F E y) = _ at hpow
  refine ⟨n, hn, hpow, integerValuation_pow_injective v hv fun x => ?_⟩
  rw [← hw x, IsScalarTower.algebraMap_apply k F E, hpow,
    henselianExtensionValuation_algebraMap, ← pow_mul, Nat.mul_comm]

/-- A power relation over an intermediate field restricts to the same power
relation over a field where the valuations agree. -/
theorem valuation_power_restrict
    {vF : Valuation F (WithZero (Multiplicative ℤ))}
    (w : Valuation E (WithZero (Multiplicative ℤ))) {r : ℕ}
    (hF : vF.comap (algebraMap k F) = v)
    (hE : ∀ y : F, w (algebraMap F E y) = vF y ^ r) (x : k) :
    w (algebraMap k E x) = v x ^ r := by
  rw [IsScalarTower.algebraMap_apply k F E, hE]
  exact congrArg (· ^ r) (DFunLike.congr_fun hF x)

omit [IsScalarTower k F E] in
/-- Two positive power relations on the same surjectively normalized
intermediate valuation have equal exponents. -/
theorem valuation_power_exponent_eq
    {vF : Valuation F (WithZero (Multiplicative ℤ))} (hvF : Function.Surjective vF)
    (w : Valuation E (WithZero (Multiplicative ℤ))) {n m : ℕ}
    (hn : ∀ y : F, w (algebraMap F E y) = vF y ^ n)
    (hm : ∀ y : F, w (algebraMap F E y) = vF y ^ m) : n = m :=
  integerValuation_pow_injective vF hvF fun y => (hn y).symm.trans (hm y)

end Langlands.Geometry.Building
