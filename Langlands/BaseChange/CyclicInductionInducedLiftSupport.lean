import Langlands.BaseChange.KappaOrbitalDescent
import Langlands.BaseChange.CyclicInductionLeviRestriction
import Langlands.BaseChange.LeviClassSystem

/-!
# Supports of constant terms and trivially weighted orbital integrals

Auxiliary results for the descent of `κ`-lifts to a block Levi subgroup. If a Schwartz–Bruhat
function on `GL_n(E)` vanishes outside a set of elements described by their characteristic
polynomials, its `κ`-weighted constant term vanishes at the block diagonal elements outside that
set (`kappaParabolicConstantTerm_eq_zero_of_charpoly`); in particular the constant term of a
function supported in the regular semisimple set is supported in the elements whose image in
`GL_n(E)` is regular semisimple. An orbital integral weighted by a trivial character is the
ordinary orbital integral (`weightedOrbitalIntegral_eq_orbitalIntegral`). See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory GeneralLinear HarmonicAnalysis JacquetLanglands TraceFormula
open QuotientIntegration

universe u v

section Support

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n)
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

/-- If `φ` vanishes at every element whose characteristic polynomial fails `Q`, then its
`κ`-weighted constant term vanishes at every block diagonal element whose characteristic
polynomial fails `Q`. -/
theorem kappaParabolicConstantTerm_eq_zero_of_charpoly (κ : Eˣ →* Circle) (hκ : Continuous κ)
    (Q : Polynomial E → Prop) (φ : SchwartzBruhat (GeneralLinear n E))
    (hφ : ∀ g : GeneralLinear n E, φ g ≠ 0 → Q (g : Matrix (Fin n) (Fin n) E).charpoly)
    (x : B.Levi E) (hx : ¬ Q (B.leviEmbedding E x : Matrix (Fin n) (Fin n) E).charpoly) :
    kappaParabolicConstantTerm E B κ hκ φ x = 0 := by
  rw [kappaParabolicConstantTerm_apply]
  have h0 : ∀ (u : B.unipotentRadical E) (k : standardMaximalCompact E n),
      φ ((k : GeneralLinear n E)⁻¹ * B.leviEmbedding E x *
        ((u : B.parabolic E) : GeneralLinear n E) * k) = 0 := by
    intro u k
    by_contra hne
    apply hx
    have h := hφ _ hne
    have hu : ((u : B.parabolic E) : GeneralLinear n E) ∈ B.unipotentSubgroup E :=
      ⟨(u : B.parabolic E), u.2, rfl⟩
    rwa [mul_assoc ((k : GeneralLinear n E)⁻¹) (B.leviEmbedding E x), charpoly_conj,
      charpoly_leviEmbedding_mul_unipotent B x hu] at h
  simp [h0]

/-- The `κ`-weighted constant term of a function supported in the regular semisimple set is
supported in the block diagonal elements that are regular semisimple in `GL_n(E)`. -/
theorem isRegularSemisimple_of_kappaParabolicConstantTerm_ne_zero (κ : Eˣ →* Circle)
    (hκ : Continuous κ) (φ : SchwartzBruhat (GeneralLinear n E))
    (hφ : IsRegularSupported (φ : GeneralLinear n E → ℂ)) (x : B.Levi E)
    (hx : kappaParabolicConstantTerm E B κ hκ φ x ≠ 0) :
    IsRegularSemisimple (B.leviEmbedding E x) := by
  by_contra h
  exact hx (kappaParabolicConstantTerm_eq_zero_of_charpoly B κ hκ (fun p => p.Separable) φ
    (fun g hg => hφ g hg) x h)

end Support

section RestrictionSupport

variable {F : Type u} [Field F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] {σ₀ : E ≃ₐ[F] E} {d m : ℕ}
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]

/-- The `κ`-weighted constant term of a function on `GL_m(E)` supported in the elements with
regular semisimple restriction of scalars is supported in the block diagonal elements with
regular semisimple restriction of scalars. -/
theorem isRegularSemisimple_restriction_of_kappaParabolicConstantTerm_ne_zero
    (hcyc : IsCyclicAlgebra σ₀ d) (b : Module.Basis (Fin d) F E) (B : BlockShape m)
    (κ : Eˣ →* Circle) (hκ : Continuous κ) (f : SchwartzBruhat (GeneralLinear m E))
    (hf : ∀ g : GeneralLinear m E, f g ≠ 0 → IsRegularSemisimple (restrictionEmbedding b m g))
    (γ : B.Levi E) (hγ : kappaParabolicConstantTerm E B κ hκ f γ ≠ 0) :
    IsRegularSemisimple (restrictionEmbedding b m (B.leviEmbedding E γ)) := by
  let Q : Polynomial E → Prop := fun p => ∀ g : GeneralLinear m E,
    (g : Matrix (Fin m) (Fin m) E).charpoly = p →
      IsRegularSemisimple (restrictionEmbedding b m g)
  have hQ : ∀ g : GeneralLinear m E, f g ≠ 0 → Q (g : Matrix (Fin m) (Fin m) E).charpoly := by
    intro g hg g' hg'
    have h := hf g hg
    unfold IsRegularSemisimple at h ⊢
    rw [restrictionEmbedding_val] at h ⊢
    rwa [charpoly_restrictionMatrixAlgHom_congr hcyc b hg']
  by_contra h
  exact hγ (kappaParabolicConstantTerm_eq_zero_of_charpoly B κ hκ Q f hQ γ
    (fun hq => h (hq _ rfl)))

end RestrictionSupport

section TrivialWeight

variable {G : Type u} [Group G]

/-- An orbital integral weighted by a character with only the value `1` is the ordinary orbital
integral. -/
theorem weightedOrbitalIntegral_eq_orbitalIntegral (ω : G →* Circle) (hω1 : ∀ x, ω x = 1)
    (δ : G) (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) (f : G → ℂ) :
    weightedOrbitalIntegral ω δ hω ν f = orbitalIntegral δ ν f := by
  unfold weightedOrbitalIntegral orbitalIntegral twistedOrbitalIntegral
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    rw [weightedOrbitFunction_mk, twistedOrbitFunction_mk, hω1, MonoidHom.id_apply]
    simp

end TrivialWeight

end Langlands.BaseChange
