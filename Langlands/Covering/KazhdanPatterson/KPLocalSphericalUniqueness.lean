import Langlands.Covering.KazhdanPatterson.KPLocalSphericalVectors

/-!
# Uniqueness of the local spherical vector at a tame place

At a tame place `v` of the cover of `GL_r` over a number field, let `H` be a subgroup of the torus
preimage `H̃_v` containing the lifted integral torus `K̃_v ∩ H̃_v`, such that every element of `H̃_v`
commuting with `K̃_v ∩ H̃_v` lies in `H (K̃_v ∩ H̃_v)`, and let `χ` be a character of `H` trivial on
`K̃_v ∩ H`. A genuine function (for an injective character `ε` of the coefficients) that transforms
on the left by `χ` under `H`, is left invariant under the canonically lifted upper unipotents, right
invariant under the lifted level and equal to `1` at the identity is the spherical vector
`kpLocalSphericalVector` of `χ`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "U" => kpLocalLiftedUnipotent D hA
local notation "Q" => kpLocalTorusPreimage D
local notation "L" => D.liftedLevel

omit [NeZero n] in
/-- Two elements of the local torus preimage commute up to an element of the coefficients. -/
theorem exists_inl_of_mem_kpLocalTorusPreimage (v : KTheory.NumberFieldPlace K) {m y : E v}
    (hm : m ∈ Q v) (hy : y ∈ Q v) : ∃ a : A, m * y = inl (D.localCocycle v) a * (y * m) := by
  obtain ⟨s, hs⟩ := hm
  obtain ⟨t, ht⟩ := hy
  have hcomm : projection (D.localCocycle v) (m * y * (y * m)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, ← hs, ← ht, ← map_mul, ← map_mul, mul_comm s t,
      mul_inv_cancel]
  refine ⟨(m * y * (y * m)⁻¹).left, ?_⟩
  have hz : m * y * (y * m)⁻¹ = inl (D.localCocycle v) (m * y * (y * m)⁻¹).left :=
    NormalizedTwoCocycle.Extension.ext rfl hcomm
  rw [← hz, inv_mul_cancel_right]

/-- **Uniqueness of the local spherical vector.** At a tame place, a genuine function with the
laws of a normalized spherical vector for a character `χ` of a subgroup `H` as in the module
docstring is the spherical vector `kpLocalSphericalVector` of `χ`. -/
theorem eq_kpLocalSphericalVector (v : KTheory.NumberFieldPlace K) {H : Subgroup (E v)}
    (χ : H →* ℂˣ) (ε : A →* ℂˣ) (hv : v ∈ kpNumberFieldTamePlaces n) (hH : H ≤ Q v)
    (hLH : L v ⊓ Q v ≤ H)
    (hcent : ∀ x ∈ Q v, (∀ y ∈ L v ⊓ Q v, Commute x y) →
      ∃ h ∈ H, ∃ k ∈ L v ⊓ Q v, x = h * k)
    (hχ : ∀ m : H, (m : E v) ∈ L v → χ m = 1) (hε : Function.Injective ε)
    (φ : E v → ℂ) (hk : ∀ g, ∀ k ∈ L v, φ (g * k) = φ g) (h1 : φ 1 = 1)
    (hm : ∀ m : H, ∀ g, φ (m * g) = (χ m : ℂ) * φ g)
    (hu : ∀ u ∈ U v, ∀ g, φ (u * g) = φ g)
    (hgen : ∀ (a : A) g, φ (inl (D.localCocycle v) a * g) = (ε a : ℂ) * φ g) :
    φ = kpLocalSphericalVector D hA v H χ := by
  funext g
  by_cases hs : ∃ (m : H) (u : U v) (k : L v), g = (m : E v) * u * k
  · obtain ⟨m, u, k, rfl⟩ := hs
    rw [kpLocalSphericalVector_apply D hA v χ hv hH hχ, hk _ _ k.property, hm,
      ← mul_one (u : E v), hu _ u.property, h1, mul_one]
  · rw [kpLocalSphericalVector_eq_zero D hA v χ g hs]
    obtain ⟨m, hmQ, u, huU, k, hkL, rfl⟩ :=
      exists_kpLocalTorus_mul_unipotent_mul_liftedLevel D hA v hv g
    have hconj := conj_mem_kpLocalLiftedUnipotent D hA v hmQ huU
    have hφ : φ (m * u * k) = φ m := by
      rw [hk _ _ hkL, show m * u = m * u * m⁻¹ * m by group, hu _ hconj]
    rw [hφ]
    by_cases hc : ∀ y ∈ L v ⊓ Q v, Commute m y
    · exfalso
      obtain ⟨h, hh, k', hk', rfl⟩ := hcent m hmQ hc
      have hconj' := conj_mem_kpLocalLiftedUnipotent D hA v hk'.2 huU
      exact hs ⟨⟨h, hh⟩, ⟨k' * u * k'⁻¹, hconj'⟩, ⟨k' * k, mul_mem hk'.1 hkL⟩, by
        simp only
        group⟩
    · push Not at hc
      obtain ⟨y, hy, hny⟩ := hc
      obtain ⟨a, ha⟩ := exists_inl_of_mem_kpLocalTorusPreimage D v hmQ hy.2
      have ha1 : a ≠ 1 := by
        rintro rfl
        rw [map_one, one_mul] at ha
        exact hny ha
      have hεa : (ε a : ℂ) ≠ 1 := by
        intro h
        apply ha1
        apply hε
        rw [map_one]
        exact Units.ext h
      have hyH : y ∈ H := hLH hy
      have hχy : χ ⟨y, hyH⟩ = 1 := hχ ⟨y, hyH⟩ hy.1
      have key : φ m = (ε a : ℂ) * φ m := by
        calc φ m = φ (m * y) := (hk m y hy.1).symm
          _ = (ε a : ℂ) * φ (y * m) := by rw [ha, hgen]
          _ = (ε a : ℂ) * φ m := by
            rw [show y = ((⟨y, hyH⟩ : H) : E v) from rfl, hm, hχy, Units.val_one, one_mul]
      have h0 : (1 - (ε a : ℂ)) * φ m = 0 := by rw [sub_mul, one_mul, ← key, sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd (sub_eq_zero.mp h).symm hεa
      · exact h

end Langlands.KazhdanPatterson
