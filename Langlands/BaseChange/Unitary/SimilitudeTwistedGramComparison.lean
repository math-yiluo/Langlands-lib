import Langlands.BaseChange.Unitary.SimilitudeCyclicResolution
import Langlands.Shimura.Unitary.SimilitudeGramConjugacy
import Langlands.TraceFormula.TwistedOrbital

/-! # Change of twisted conjugator and the relative Gram class -/

noncomputable section

open Langlands.Shimura Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution (leftGram leftGram_mul scalarUnits scalarUnits_commute)

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false

section Conjugacy

variable {U G : Type} [CommGroup U] [Group G] {E : U →* G} {s : U →* U} {T : G →* G}
  {b b' p : U} {W V h y z : G}

/-- The twisted conjugator equation in two different trivializations. -/
theorem twisted_change_of_basis_iff (hE : Function.Injective E)
    (hs : ∀ a, E (s a) = T (E a))
    (hy : W * y = E b * T W) (hz : V * z = E b' * T V) (hp : W * h = E p * V) :
    h⁻¹ * y * T h = z ↔ p / s p = b / b' := by
  have h₁ : W * (y * T h) = E (b * s p) * T V := by
    rw [← mul_assoc, hy, mul_assoc, ← map_mul, hp, map_mul, map_mul, hs, mul_assoc]
  have h₂ : W * (h * z) = E (p * b') * T V := by
    rw [← mul_assoc, hp, mul_assoc, hz, map_mul, mul_assoc]
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_right_inj W, h₁, h₂,
    mul_left_inj, hE.eq_iff, div_eq_div_iff_mul_eq_mul, eq_comm]

/-- A conjugator of the two norms gives an element of the ordinary centralizer. -/
theorem commute_of_norm_conjugator {a n m : G}
    (hn : W * n = a * W) (hm : V * m = a * V) (hh : h⁻¹ * n * h = m) :
    Commute (W * h * V⁻¹) a := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hh
  change W * h * V⁻¹ * a = a * (W * h * V⁻¹)
  rw [← mul_left_inj V, mul_assoc (W * h * V⁻¹), ← hm, mul_assoc (W * h),
    inv_mul_cancel_left, mul_assoc a, inv_mul_cancel_right, mul_assoc W, ← hh, ← mul_assoc, hn, mul_assoc]

end Conjugacy

section Gram

variable {R A U C : Type} [CommRing R] [Ring A] [Algebra R A] [CommGroup U] [CommGroup C]
  {t : AlgebraInvolution R A} {E : U →* Aˣ} {I : C →* Aˣ} {N : U →* C} {j : Rˣ →* C}
  {p : U} {d e : C} {W V h : Aˣ} {c : Rˣ}

/-- The Gram of a change of basis is scalar exactly when the quotient of
the two Gram parameters equals the norm divided by that scalar. -/
theorem twisted_gram_scalar_iff (hi : Function.Injective I)
    (hj : ∀ c, I (j c) = scalarUnits c) (hn : ∀ p, t.leftGram (E p) = I (N p))
    (hc : ∀ p d, Commute (E p) (I d))
    (hd : t.leftGram W = I d) (he : t.leftGram V = I e) (hp : W * h = E p * V) :
    t.leftGram h = scalarUnits c ↔ N p / j c = d / e := by
  have hg : t.leftGram (W * h) = I (N p * e) := by
    rw [hp, leftGram_mul, he, (hc p e).eq, mul_assoc, ← leftGram, hn, mul_comm (N p), map_mul]
  have hscalar : W * scalarUnits c * t.units W = I (d * j c) := by
    rw [← (scalarUnits_commute c W).eq, mul_assoc, ← leftGram, hd, mul_comm d, map_mul, hj]
  rw [div_eq_div_iff_mul_eq_mul, ← hi.eq_iff, ← hg, ← hscalar, leftGram_mul,
    mul_left_inj, mul_right_inj]

/-- The multiplier equation written as a quotient. -/
private theorem multiplier_twisted_iff (a b c u : Rˣ) :
    c⁻¹ * a * u = b ↔ c / u = a / b := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, div_eq_div_iff_mul_eq_mul, eq_comm]

variable {G : Type} [Group G] {s : U →* U} {S : Rˣ →* Rˣ} {T : Aˣ →* Aˣ} {θ : G →* G}
  {b b' : U} {y z : G} {q : U × Rˣ →* C}

set_option maxHeartbeats 600000 in
/-- The comparison of twisted classes in a model of the similitude group.
The centralizer condition follows from conjugacy of the ordered norms. -/
theorem twisted_gram_equivalent_iff (u : G →* Aˣ) (m : G →* Rˣ)
    (hu : ∀ g, u (θ g) = T (u g)) (hm : ∀ g, m (θ g) = S (m g))
    (hext : ∀ g g', u g = u g' → m g = m g' → g = g')
    (hgram : ∀ g, t.leftGram (u g) = scalarUnits (m g))
    (hlift : ∀ a c, t.leftGram a = scalarUnits c → ∃ g, u g = a ∧ m g = c)
    (hE : Function.Injective E) (hs : ∀ a, E (s a) = T (E a))
    (hi : Function.Injective I) (hj : ∀ c, I (j c) = scalarUnits c)
    (hn : ∀ p, t.leftGram (E p) = I (N p)) (hc : ∀ p d, Commute (E p) (I d))
    (hq : ∀ p c, q (p, c) = N p / j c)
    (hy : W * u y = E b * T W) (hz : V * u z = E b' * T V)
    (hd : t.leftGram W = I d) (he : t.leftGram V = I e)
    (hcent : ∀ g, g⁻¹ * y * θ g = z → ∃ p, E p = W * u g * V⁻¹)
    (Q : Aˣ → Rˣ → Prop) :
    (∃ g, g⁻¹ * y * θ g = z ∧ Q (W * u g * V⁻¹) (m g)) ↔
    (∃ v : U × Rˣ, v / (s.prodMap S) v = (b, m y) / (b', m z) ∧
      q v = d / e ∧ Q (E v.1) v.2) := by
  constructor
  · rintro ⟨g, hg, hQ⟩
    obtain ⟨p, hp⟩ := hcent g hg
    have hw : W * u g = E p * V := by rw [hp, inv_mul_cancel_right]
    have h₁ := congrArg u hg
    have h₂ := congrArg m hg
    rw [map_mul, map_mul, map_inv, hu] at h₁
    rw [map_mul, map_mul, map_inv, hm] at h₂
    refine ⟨(p, m g), Prod.ext ((twisted_change_of_basis_iff hE hs hy hz hw).mp h₁)
      ((multiplier_twisted_iff _ _ _ _).mp h₂), ?_, by simpa only [hp] using hQ⟩
    rw [hq]
    exact (twisted_gram_scalar_iff hi hj hn hc hd he hw).mp (hgram g)
  · rintro ⟨⟨p, c⟩, hp, hq', hQ⟩
    let a := W⁻¹ * (E p * V)
    have hw : W * a = E p * V := mul_inv_cancel_left _ _
    rw [hq] at hq'
    obtain ⟨g, hug, hmg⟩ := hlift a c ((twisted_gram_scalar_iff hi hj hn hc hd he hw).mpr hq')
    refine ⟨g, hext _ _ ?_ ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, hu, hug]
      exact (twisted_change_of_basis_iff hE hs hy hz hw).mpr (congrArg Prod.fst hp)
    · rw [map_mul, map_mul, map_inv, hm, hmg]
      exact (multiplier_twisted_iff _ _ _ _).mpr (congrArg Prod.snd hp)
    · rw [hug, hmg, hw, mul_inv_cancel_right]
      exact hQ

end Gram

end Langlands.BaseChange.Unitary
