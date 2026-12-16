import Langlands.Ngo.Local.Monodromy
import Langlands.Endoscopy.DualWeylStabilizer

/-! # Transport of the Weyl condition on dual torus points -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Multiplicative

universe u v w t z r s l m

/-- Transport of a field-valued point of the dual torus along a datum automorphism. -/
def transportDualPoint (D : BasedDatum) {K : Type*} [Field K] (a : D.datum.Aut)
    (κ : Multiplicative D.Y →* Kˣ) : Multiplicative D.Y →* Kˣ :=
  κ.comp a.coweightMap.toAddMonoidHom.toMultiplicative

/-- The Weyl criterion is preserved by simultaneous transport of the root datum,
inertia and the dual torus point. This includes automorphisms normalizing inertia.
Right translation of a chosen point in a free orbit gives inverse conjugation. -/
def WeylTransportStatement : Prop :=
  ∀ (D : BasedDatum.{u,v,w}) {K : Type z} [Field K] (κ : Multiplicative D.Y →* Kˣ),
    (∀ {I : Type t} [Group I] (π π' : I →* D.datum.weylGroup) (a : D.datum.Aut)
      (δ : I ≃* I) (_ : ∀ σ, (π' (δ σ)).val = a * (π σ).val * a⁻¹),
      π.range ≤ dualRootWeyl D κ ↔ π'.range ≤ dualRootWeyl D (transportDualPoint D a κ)) ∧
    (∀ (F : Type r) [Field F] {Ω : Type s} [Field Ω] [Algebra F Ω]
      {k : Type l} [Field k] [Algebra k Ω] {A : Type m} [CommRing A] [Algebra k A]
      (ρ : D.datum.weylGroup →* (A →ₐ[k] A)) (x : A →ₐ[k] Ω) (h : HasFreeOrbit F ρ x)
      (u : D.datum.weylGroup),
      ∃ h' : HasFreeOrbit F ρ (x.comp (ρ u)),
        (∀ σ, monodromy F ρ (x.comp (ρ u)) h' σ = u⁻¹ * monodromy F ρ x h σ * u) ∧
        ((monodromy F ρ x h).range ≤ dualRootWeyl D κ ↔
          (monodromy F ρ (x.comp (ρ u)) h').range ≤
            dualRootWeyl D (transportDualPoint D (u⁻¹).val κ)))

end Langlands.Ngo.Local
