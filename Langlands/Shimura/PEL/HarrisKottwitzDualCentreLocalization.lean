import Langlands.Global.Arithmetic.ChebotarevPrimeRealizationProof

/-! # Finite-level localization for the dual centre with quadratic action -/

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

open NumberField IsDedekindDomain

section Sign

variable {Γ B : Type*} [Group Γ] [CommGroup B]

/-- The action of a quadratic character by identity and inversion. -/
def quadraticAction (ε : Γ →* Multiplicative (ZMod 2)) (s : Γ) (z : B) : B :=
  if ε s = 1 then z else z⁻¹

private theorem quadratic_eq_of_ne_one {x y : Multiplicative (ZMod 2)}
    (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by
  change Multiplicative.toAdd x = Multiplicative.toAdd y
  apply ZMod.val_injective 2
  have hx' := (ZMod.val_eq_zero (Multiplicative.toAdd x)).not.mpr hx
  have hy' := (ZMod.val_eq_zero (Multiplicative.toAdd y)).not.mpr hy
  have hxlt := ZMod.val_lt (Multiplicative.toAdd x)
  have hylt := ZMod.val_lt (Multiplicative.toAdd y)
  omega

/-- For a centre on which the action is by a quadratic character, a cocycle
which is a coboundary at each element is a single coboundary. -/
theorem exists_global_coboundary_of_quadraticAction
    (ε : Γ →* Multiplicative (ZMod 2)) (a : Γ → B)
    (ha : ∀ s t, a (s * t) = a s * quadraticAction ε s (a t))
    (hpoint : ∀ s, ∃ z, a s = z⁻¹ * quadraticAction ε s z) :
    ∃ z, ∀ s, a s = z⁻¹ * quadraticAction ε s z := by
  have hker {s : Γ} (hs : ε s = 1) : a s = 1 := by
    obtain ⟨z, hz⟩ := hpoint s
    simpa [quadraticAction, hs] using hz
  by_cases h : ∃ t, ε t ≠ 1
  · obtain ⟨t, ht⟩ := h
    obtain ⟨z, hz⟩ := hpoint t
    refine ⟨z, fun s => ?_⟩
    by_cases hs : ε s = 1
    · simpa [quadraticAction, hs] using hker hs
    · have hst : ε (s * t⁻¹) = 1 := by
        rw [map_mul, map_inv, quadratic_eq_of_ne_one hs ht, mul_inv_cancel]
      have hconst : a s = a t := by
        simpa only [inv_mul_cancel_right, hker hst, quadraticAction, ite_eq_left hst, one_mul]
          using ha (s * t⁻¹) t
      simpa [quadraticAction, hs, ht, hconst] using hz
  · push Not at h
    exact ⟨1, fun s => by simpa [quadraticAction, h s] using hker (h s)⟩

end Sign

/-- For a finite Galois group acting by a quadratic character, coboundary
identities at all unramified Frobenius elements outside a finite set imply the
global coboundary identity. -/
theorem exists_global_coboundary_of_frobenius
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {B : Type*} [CommGroup B]
    (ε : (L ≃ₐ[K] L) →* Multiplicative (ZMod 2)) (a : (L ≃ₐ[K] L) → B)
    (ha : ∀ s t, a (s * t) = a s * quadraticAction ε s (a t))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hlocal : ∀ (p : HeightOneSpectrum (𝓞 K)), p ∉ S →
      ∀ (q : HeightOneSpectrum (𝓞 L)), q.asIdeal.LiesOver p.asIdeal →
        Algebra.IsUnramifiedAt (𝓞 K) q.asIdeal →
        ∀ s : L ≃ₐ[K] L, (RingOfIntegers.mapAlgHom s).IsArithFrobAt q.asIdeal →
          ∃ z, a s = z⁻¹ * quadraticAction ε s z) :
    ∃ z, ∀ s, a s = z⁻¹ * quadraticAction ε s z := by
  apply exists_global_coboundary_of_quadraticAction ε a ha
  intro s
  obtain ⟨p, hp, q, hqp, hq, hfrob⟩ :=
    Langlands.Global.chebotarevPrimeRealizationStatement K L s S
  exact hlocal p hp q hqp hq s hfrob

end Langlands.Shimura.KottwitzGlobal
