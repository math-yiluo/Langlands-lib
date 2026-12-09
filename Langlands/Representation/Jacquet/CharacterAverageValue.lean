import Langlands.Representation.Jacquet.CharacterAveraging

/-! # Covariant partial values are determined by an equivariant form -/

noncomputable section

namespace Langlands.Jacquet.Localization

open Compact Whittaker

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable {ρ : Representation ℂ G V} {N : Subgroup G} {χ : N →* ℂˣ}
variable (hρ : IsSmooth ρ) (hχ : IsOpen (χ.ker : Set N))

include hρ hχ in
/-- A relation `H v z` ("`v` has value `z`") that is closed under linear combinations
and `χ`-covariant under `N` is preserved, with the same value, by every twisted
compact average. -/
theorem characterAverage_value (H : V → ℂ → Prop)
    (hadd : ∀ v w z z', H v z → H w z' → H (v + w) (z + z'))
    (hsmul : ∀ (c : ℂ) v z, H v z → H (c • v) (c * z))
    (hcov : ∀ (n : N) v z, H v z → H (ρ n v) (χ n * z))
    (K : OpenSubgroup N) (hK : IsCompact (K : Set N)) {v : V} {z : ℂ} (hv : H v z) :
    H (characterAverage hρ hχ K hK v) z := by
  classical
  let π := (twistedRestriction ρ N χ).comp K.toSubgroup.subtype
  let := finite_orbit_twistedRestriction hρ hχ K hK v
  let := Fintype.ofFinite (orbit π v)
  rw [characterAverage_eq_orbitMean, orbitMean_eq_smul_sum]
  have hzero : H 0 0 := by simpa using hsmul 0 v z hv
  have hmem : ∀ x : orbit π v, H x.val z := by
    rintro ⟨_, ⟨k, rfl⟩⟩
    change H (twistedRestriction ρ N χ (k : N) v) z
    rw [twistedRestriction_apply]
    have h := hsmul ((χ (k : N) : ℂ)⁻¹) _ _ (hcov (k : N) v z hv)
    rwa [← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul] at h
  have hsum : ∀ s : Finset (orbit π v), H (∑ x ∈ s, x.val) (s.card * z) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have h := hadd _ _ _ _ (hmem a) ih
      convert h using 1
      push_cast
      ring
  have hcard : (Fintype.card (orbit π v) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h := hsmul ((Fintype.card (orbit π v) : ℂ)⁻¹) _ _ (hsum Finset.univ)
  rwa [Finset.card_univ, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul] at h

variable (S : ℕ → OpenSubgroup N) (hS : ∀ k, IsCompact (S k : Set N))
variable (hmono : Monotone S) (hcover : ∀ n : N, ∃ k, n ∈ S k)

include hρ hχ hS hmono hcover in
/-- Let `H v z` be a single-valued relation closed under linear combinations and
`χ`-covariant under `N`. If an `N`-stable subspace `V'` and the character relations
span `V`, and every `v ∈ V'` has value `J v` for a `χ`-equivariant form `J`, then every
value of `H` is the value of `J`. -/
theorem eq_of_characterAverage_value (H : V → ℂ → Prop)
    (hunique : ∀ v z w, H v z → H v w → z = w)
    (hadd : ∀ v w z z', H v z → H w z' → H (v + w) (z + z'))
    (hsmul : ∀ (c : ℂ) v z, H v z → H (c • v) (c * z))
    (hcov : ∀ (n : N) v z, H v z → H (ρ n v) (χ n * z))
    (J : functionals N χ ρ) (V' : Submodule ℂ V)
    (hV' : ∀ (n : N) (v : V), v ∈ V' → ρ n v ∈ V')
    (hV'J : ∀ v ∈ V', H v (J.val v)) (htop : relations ρ N χ ⊔ V' = ⊤)
    {v : V} {z : ℂ} (hv : H v z) : z = J.val v := by
  obtain ⟨k₀, hk₀⟩ := eventually_characterAverage_mem hρ hχ S hS hmono hcover V' hV' htop v
  have ha := characterAverage_value hρ hχ H hadd hsmul hcov (S k₀) (hS k₀) hv
  have hJa := hV'J _ (hk₀ k₀ le_rfl)
  rw [hunique _ _ _ ha hJa, functional_characterAverage]

end Langlands.Jacquet.Localization
