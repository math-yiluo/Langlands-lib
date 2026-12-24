import Langlands.Stabilization.Singular.SignDefect
import Langlands.GaloisCohomology.Field.Modules
import Langlands.Cohomology.Profinite.Cup.Basic

/-! # The degree two Galois class of a sign cocycle -/

noncomputable section

namespace Langlands.Stabilization.Singular

open CategoryTheory ProfiniteCohomology GaloisCohomology

set_option autoImplicit false

/-- The image of a sign in the multiplicative coefficient module in additive notation. -/
def signCoefficient (Ω : Type) [Field Ω] (s : ℤˣ) : Additive Ωˣ :=
  Additive.ofMul (Units.map (Int.castRingHom Ω).toMonoidHom s)

/-- The sign cocycle represents a given class in continuous degree two cohomology. -/
def RepresentsSign (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    (z : Gal(Ω/F) → Gal(Ω/F) → ℤˣ) (x : cohomology (unitsModule F Ω) 2) : Prop :=
  ∃ c : cocycles (unitsModule F Ω) 2, cohomologyπ (unitsModule F Ω) 2 c = x ∧
    ∀ σ τ, cochainOf (unitsModule F Ω) (cocycleι (unitsModule F Ω) 2 c) ![σ, τ] =
      signCoefficient Ω (z σ τ)

/-- Passage to a two-torsion class and compatibility with a change of cocycle after restriction. -/
def SignClassStatement : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    (z : Gal(Ω/F) → Gal(Ω/F) → ℤˣ), IsSignCocycle z →
    (∃! x, RepresentsSign F Ω z x) ∧
    ∀ x, RepresentsSign F Ω z x → x + x = 0 ∧ (z = 1 → x = 0) ∧
    ∀ (K M : Type) [Field K] [Field M] [Algebra K M] [IsGalois K M]
      (φ : Gal(M/K) →ₜ* Gal(Ω/F))
      (f : Rep.res (φ : Gal(M/K) →* Gal(Ω/F)) (unitsModule F Ω) ⟶ unitsModule K M),
    (∀ s, f.hom (signCoefficient Ω s) = signCoefficient M s) →
    ∀ (w : Gal(M/K) → Gal(M/K) → ℤˣ) (r : Gal(M/K) → ℤˣ), IsLocallyConstant r →
    (∀ σ τ, w σ τ = z (φ σ) (φ τ) * (r σ * r τ * (r (σ * τ))⁻¹)) →
    ∀ y, RepresentsSign K M w y → y = ProfiniteCohomology.map φ f 2 x

end Langlands.Stabilization.Singular
