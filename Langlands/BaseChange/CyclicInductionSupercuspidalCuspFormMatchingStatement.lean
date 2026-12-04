import Langlands.BaseChange.KappaLift
import Langlands.BaseChange.CuspForm
import Langlands.ClassFieldTheory.Local.Norms
import Langlands.Representation.Classification.Supercuspidal
import Mathlib.RepresentationTheory.Irreducible

/-!
# Matching cusp forms for cyclic automorphic induction of a supercuspidal representation

For a nonarchimedean local field `F` of characteristic zero, a cyclic extension `E/F` of
degree `d` with generator `σ₀`, a character `κ` of `F^×` whose kernel is the norm group of
`E`, and an irreducible supercuspidal representation `τ` of `GL_m(E)` that is isomorphic to
none of its conjugates `τ ∘ σ₀^k`, `0 < k < d`: for all Haar measures there are cusp forms
`φ` on `GL_{md}(F)` and `f` on `GL_m(E)` with matching `κ`-orbital integrals
(`AreKappaMatching`), such that the traces of `τ` and of its conjugates on `f` are one and
the same nonzero number.

This is the local input at the first special place in the simple trace formula comparison
of Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)*
(1995), §7 (Theorem 7.7, printed pp. 167–169), for a given cuspidal representation whose
component there is such a `τ`. Their Theorem 7.9 (printed p. 172) constructs, at a place
inert and unramified, matching functions supported in the elliptic regular set, each a finite
linear combination of coefficients of supercuspidal representations, with orbital integrals
that do not vanish identically; it imposes no given component and no prescribed trace. The
common nonzero trace on a given component and its conjugates is the feature of this derived
statement. Statement only. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uW

/-- Matching cusp forms for a supercuspidal representation `τ` of `GL_m(E)` that is not
isomorphic to any conjugate `τ ∘ σ₀^k` with `0 < k < d`. For all Haar measures `μG` on
`GL_{md}(F)` and `μH` on `GL_m(E)` (Borel σ-algebras) there are Schwartz–Bruhat functions `φ`
on `GL_{md}(F)` and `f` on `GL_m(E)` with vanishing constant terms, with matching
`κ`-orbital integrals for the basis `b` and the element `e₀`, and a nonzero `a` such that
`tr τ(f) = a` and `tr (τ ∘ σ₀^k)(f) = a` for every `k < d`. -/
def CyclicInductionSupercuspidalCuspFormMatchingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ₀ d → 0 < m →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear m E) W) (hτ : GeneralLinear.IsSupercuspidal τ),
      τ.IsIrreducible →
      (∀ k : ℕ, 0 < k → k < d → ¬ IsSigmaStable (σ₀ ^ k) m τ) →
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
      haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
      letI : MeasurableSpace (GeneralLinear m E) := borel _
      haveI : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
      ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
        (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure],
      ∃ (φ : SchwartzBruhat (GeneralLinear (m * d) F)) (f : SchwartzBruhat (GeneralLinear m E))
        (a : ℂ),
        HasVanishingConstantTerms (φ : GeneralLinear (m * d) F → ℂ) ∧
        HasVanishingConstantTerms (f : GeneralLinear m E → ℂ) ∧
        AreKappaMatching b κ σ₀ e₀ μG μH φ f ∧
        a ≠ 0 ∧
        Character.distribution μH τ hτ.1 f = a ∧
        ∀ k : ℕ, k < d →
          ∀ hk : IsAdmissible (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom),
            Character.distribution μH (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom) hk f = a

end Langlands.BaseChange
