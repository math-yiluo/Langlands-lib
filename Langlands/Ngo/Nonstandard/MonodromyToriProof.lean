import Langlands.Ngo.Nonstandard.WeylMonodromyProof

/-! # Matching monodromy intertwines the Galois actions on characters -/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

universe u

/-- Matching both monodromy coordinates gives the rational character square
for the actual Galois representations in the supplied integral coordinates. -/
theorem monodromyTori {A B : BasedDatum} (ψ : Isogeny A B)
    {D : Type*} [Group D] (a : D →* A.datum.Aut) (b : D →* B.datum.Aut)
    (e : A.datum.weylGroup ≃* B.datum.weylGroup)
    {F : Type u} [Field F] {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : A.X ≃ₗ[ℤ] geometricCharacters T) (j : B.X ≃ₗ[ℤ] geometricCharacters U) :
    MonodromyToriStatement ψ a b e i j := by
  intro hab he π ρ hπ hρ hmatch σ
  obtain ⟨E, hE, _⟩ := (weylMonodromy ψ a b e hab he).2
  obtain ⟨hl, hr, hs⟩ := hE (π σ)
  have hσ : ρ σ = E (π σ) := SemidirectProduct.ext
    ((hmatch σ).1.trans hl.symm) ((hmatch σ).2.trans hr.symm)
  rw [hπ σ, hρ σ, hσ]
  exact hs

end Langlands.Ngo.Nonstandard
