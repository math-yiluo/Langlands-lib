import Langlands.AbelianVariety.FiniteField.HondaTateExistenceStatement
import Langlands.AbelianVariety.FiniteField.SimpleFrobeniusFactorProof
import Langlands.AbelianVariety.FiniteField.WeilPowerComparisonProof
import Langlands.AbelianVariety.FiniteField.HarrisPrimeCardProof
import Langlands.AbelianVariety.FiniteField.WeilCMCountsProof
import Langlands.AbelianVariety.FiniteField.CMTypeCountsProof
import Langlands.AbelianVariety.FiniteField.WeilCMFieldProof
import Langlands.AbelianVariety.FiniteField.CMTypeReduction
import Langlands.AbelianVariety.FiniteField.WeilRestrictionFrobeniusProof
import Mathlib.FieldTheory.Finite.GaloisField
import WeilConjectures.Mathlib.NumberTheory.Padics.Complex

/-! # Existence in the Honda–Tate classification -/

open NumberField IsDedekindDomain Langlands.Shimura Polynomial

namespace Langlands.AbelianVariety

private lemma extension_of_card_pow (k K : Type) [Field k] [Field K] [Finite k] [Finite K]
    (p a r : ℕ) [hp : Fact p.Prime] (hk : Nat.card k = p ^ a)
    (hK : Nat.card K = p ^ (a * r)) : ∃ _ : Algebra k K, Module.finrank k K = r := by
  let : Fintype k := Fintype.ofFinite k
  let : Fintype K := Fintype.ofFinite K
  have : CharP k p := charP_of_card_eq_prime_pow (by rwa [Fintype.card_eq_nat_card] :
    Fintype.card k = p ^ a)
  have : CharP K p := charP_of_card_eq_prime_pow (by rwa [Fintype.card_eq_nat_card] :
    Fintype.card K = p ^ (a * r))
  let : Algebra (ZMod p) k := ZMod.algebra _ _
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  have he : Module.finrank (ZMod p) K = Module.finrank (ZMod p) k * r := by
    apply Nat.pow_right_injective hp.out.one_lt
    dsimp only
    rw [FiniteField.pow_finrank_eq_natCard, hK, pow_mul p a, ← hk,
      pow_mul, FiniteField.pow_finrank_eq_natCard]
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (dvd_of_mul_right_eq r he.symm)
  let : Algebra k K := i.toAlgebra
  refine ⟨this, ?_⟩
  apply Nat.pow_right_injective (show 1 < Nat.card k from Finite.one_lt_card)
  dsimp only
  rw [← Module.natCard_eq_pow_finrank, hK, pow_mul, hk]

theorem hondaTateExistence : HondaTateExistenceStatement := by
  intro k _ _ α hα
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨p, _, a, hp, hk⟩ := FiniteField.card' k
  have : Fact p.Prime := ⟨hp⟩
  rw [Fintype.card_eq_nat_card] at hk
  rw [hk] at hα
  obtain ⟨L, _, _, _, σ, x, rfl, hd⟩ := weilCMField p a a.pos α hα
  obtain ⟨n, hn⟩ := weilCMCounts L p a a.pos x hα.integral_preimage hα.mul_complexConj hd
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringEquiv_complex p
  let θ := ι.symm
  obtain ⟨Φ, hΦ⟩ := cmTypeCounts L p θ.toRingHom n (fun w hw =>
    (hn w hw).1.trans (harrisPrimeCard L p θ.toRingHom w hw).symm)
  obtain ⟨b, π, _hb, _, hπ, hv, hB⟩ := cmTypeReduction L p θ Φ
  have he (w : HeightOneSpectrum (𝓞 L)) (hw : (p : 𝓞 L) ∈ w.asIdeal) :
      (w.valuation L x) ^ b = (w.valuation L π) ^ (a : ℕ) := by
    apply (hn w hw).2 b π
    rw [← hΦ w hw]
    exact hv w hw
  obtain ⟨d, hd, hx⟩ := weilPowerComparison L σ p a b x π hα (hπ σ) he
  obtain ⟨K, _, _, hK, B, _, _, hmin⟩ := hB (a * d) (Nat.mul_pos a.pos hd)
  rw [mul_left_comm b (a : ℕ)] at hK
  obtain ⟨_, hr⟩ := extension_of_card_pow k K p a (b * d) hk hK
  obtain ⟨A, _, _, hA⟩ := weilRestrictionFrobenius k K B
  apply simpleFrobeniusFactor k A (σ x)
  rw [hA, hmin, hr, aeval_comp, map_pow, aeval_X, ← map_pow, hx]
  let f := σ.toRatAlgHom
  rw [← minpoly.algHom_eq f f.injective (π ^ ((a : ℕ) * d))]
  exact minpoly.aeval ℚ (σ (π ^ ((a : ℕ) * d)))

end Langlands.AbelianVariety
