import Langlands.Stabilization.Singular.BrauerSign
import Langlands.Stabilization.Singular.SignClass

/-! # Localization of signs from lifted adjoint cocycles -/

noncomputable section

namespace Langlands.Stabilization.Singular

open ProfiniteCohomology Galois GaloisCohomology NumberField IsDedekindDomain

set_option autoImplicit false

/-- The data on geometric points used to compute a sign by a central boundary. -/
structure SignPresentation (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] where
  H : Type
  [group : Group H]
  a : Gal(Ω/F) →* MulAut H
  orbit : ∀ h, IsLocallyConstant fun σ => a σ h
  c : AdjointLift a
  χ : Subgroup.center H →* ℤˣ
  invariant : ∀ σ (x y : Subgroup.center H), a σ x.val = y.val → χ x = χ y

attribute [instance] SignPresentation.group

namespace SignPresentation

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]

/-- The sign read from the image of the central defect in degree two. -/
def HasSign (P : SignPresentation F Ω) (ε : ℤˣ) : Prop :=
  ∃ x, RepresentsSign F Ω (P.c.signs P.χ) x ∧ brauerSign x = ε

/-- Restriction along `φ`, allowing extension of geometric points, conjugating
 the adjoint cocycle by `d`, and changing its lift by a central cochain `t`. -/
def IsRestriction {K M : Type} [Field K] [Field M] [Algebra K M] [IsGalois K M]
    (P : SignPresentation F Ω) (Q : SignPresentation K M) (φ : Gal(M/K) →ₜ* Gal(Ω/F)) : Prop :=
  ∃ ψ : P.H →* Q.H, (∀ σ h, Q.a σ (ψ h) = ψ (P.a (φ σ) h)) ∧
    (∀ (x : Subgroup.center P.H) (y : Subgroup.center Q.H), ψ x.val = y.val → P.χ x = Q.χ y) ∧
    ∃ (d : Q.H) (t : Gal(M/K) → Subgroup.center Q.H), IsLocallyConstant t ∧
      ∀ σ, Q.c.u σ = (t σ).val * (d⁻¹ * ψ (P.c.u (φ σ)) * Q.a σ d)

end SignPresentation

/-- Well-definedness, change of presentation and the global product for compatible signs. -/
def SignLocalizationStatement : Prop :=
  (∀ {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    (P : SignPresentation F Ω), (∃! ε, P.HasSign ε) ∧ (P.χ = 1 → P.HasSign 1) ∧
    ∀ (Q : SignPresentation F Ω), P.IsRestriction Q (.id _) →
      ∀ ε, P.HasSign ε ↔ Q.HasSign ε) ∧
  ∀ {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
    (ι : PlaceEmbeddings F Ω) (P : SignPresentation F Ω)
    (e : HeightOneSpectrum (𝓞 F) → ℤˣ) (arch : InfinitePlace F → ℤˣ),
    (∀ v, ∃ Q : SignPresentation (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F)),
      P.IsRestriction Q (decompositionHom (v.adicCompletion F) (ι.finite v)) ∧ Q.HasSign (e v)) →
    (∀ w, ∃ Q : SignPresentation w.Completion (AlgebraicClosure w.Completion),
      P.IsRestriction Q (decompositionHom w.Completion (ι.infinite w)) ∧ Q.HasSign (arch w)) →
    (Function.mulSupport e).Finite ∧ (∏ᶠ v, e v) * ∏ w, arch w = 1

end Langlands.Stabilization.Singular
