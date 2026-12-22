import Langlands.Stabilization.Coefficient.Levi
import Langlands.Stabilization.Coefficient.ComparisonProof
import Langlands.Stabilization.Coefficient.DeltaProof
import Langlands.Stabilization.Coefficient.AutomorphismsProof
import Langlands.Stabilization.Coefficient.ArthurDeterminantProof
import Langlands.Stabilization.Descent.CentreLocalizationProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Levi descent of the global coefficient: proof

Proof of `CoefficientLeviDescentStatement`, the coefficient proposition of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, VI.6.2. -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter Descent

universe u

/-- A restriction of character modules with a permuted basis of its kernel gives
localization kernels of the same order, by the isomorphism of VI.6.1. -/
private theorem kerOne_card_eq
    {F X M : Type} [Field F] [NumberField F] [AddCommGroup X] [AddCommGroup M]
    {ρ : Representation ℤ Gal(AlgebraicClosure F/F) X}
    {σ : Representation ℤ Gal(AlgebraicClosure F/F) M}
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))
    (hσ : IsOpen (σ.ker : Set Gal(AlgebraicClosure F/F)))
    (h : LeviCentreRestriction ρ σ) : Nat.card (kerOne σ hσ) = Nat.card (kerOne ρ hρ) := by
  obtain ⟨p, hp, surj, ι, fin, b, perm⟩ := h
  obtain ⟨e, _⟩ := centreLocalization ρ σ hρ hσ p hp surj b perm
  exact Nat.card_congr e.toEquiv

/-- The rational identity left after substituting the two rewritten coefficients. -/
private theorem cancelLevi {i t k j j' a b c d : ℚ} (hk : 0 < k)
    (hj : 0 < j) (hj' : 0 < j') (hc : 0 < c) (hd : 0 < d) (hb : 0 < b)
    (hi : i = j⁻¹ * a⁻¹ * k * c⁻¹) (ht : t = j'⁻¹ * b⁻¹ * k * d⁻¹) :
    i * (j⁻¹ * j' * (c⁻¹ * d))⁻¹ * t⁻¹ = a⁻¹ * b := by
  rw [hi, ht]
  field_simp

/-- Mœglin–Waldspurger VI.6.2: equality of the localization kernel orders, positivity
of both Levi factors, and the quotient of the two global coefficients. -/
theorem coefficientLeviDescent : CoefficientLeviDescentStatement.{u} := by
  intro W _ _ F _ _ L R a b D E A B hL hD hR hE hG hH
  have eG : A.G.kernelOrder = B.G.kernelOrder := kerOne_card_eq _ _ hG
  have eH : A.H.kernelOrder = B.H.kernelOrder := kerOne_card_eq _ _ hH
  have ek : k A = k B := by rw [k, k, eG, eH]
  obtain ⟨hk, _, _, _, hi, _⟩ := mwArthurCoefficient A hL hD
  obtain ⟨_, _, _, _, ht, _⟩ := mwArthurCoefficient B hR hE
  obtain ⟨_, _, _, _, _, hc, _⟩ := deltaFacts A
  obtain ⟨_, _, _, _, _, hd, _⟩ := deltaFacts B
  obtain ⟨_, _, hj, _⟩ := arthurDeterminant A
  obtain ⟨_, _, hj', _⟩ := arthurDeterminant B
  obtain ⟨_, _, _, _, _, _, _, _, _, hb, _⟩ := automorphismIndices B hR hE
  have h : iLevi D E = (barredCentreOrder D : ℚ)⁻¹ * barredCentreOrder E := by
    rw [iLevi, ite_eq_left A.elliptic]
  have ip : 0 < iLevi D E := by rw [h]; positivity
  refine ⟨eG, eH, ek, ip, by unfold iPrimeLevi; positivity, ?_⟩
  rw [iPrimeLevi, h]
  rw [← ek] at ht
  exact cancelLevi hk hj hj' (by exact_mod_cast hc) (by exact_mod_cast hd)
    (by exact_mod_cast hb) hi ht

end Langlands.Stabilization.Coefficient
