import Langlands.BaseChange.CuspForm
import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.Group.GL.LocalFieldTopology

/-!
# Statement: a cusp form with nonvanishing `κ`-orbital integrals for unramified `κ`

Let `F` be a nonarchimedean local field of characteristic zero, `n > 0`, and `κ` an unramified
character of `F^×` with `κ ^ n = 1`. Then some Schwartz–Bruhat function on `GL_n(F)` with
vanishing constant terms (`HasVanishingConstantTerms`) has nonzero `κ`-orbital integrals
(`kappaOrbitalIntegral`) at every point of a nonempty open set of regular elliptic elements
whose centralizers lie in the kernel of `κ ∘ det`. This is a derived local input for an
adaptation, of the kind suggested by Waldspurger (1991), III.1 (printed pp. 858–859), of the
global argument of Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
`p`-adiques* (1984), A.2.c (printed pp. 46–48). Henniart (1986), 5.20 (printed pp. 176–177),
carries out the closely related unramified elliptic calculation. Statement only; not proved
here. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Langlands.QuotientIntegration Langlands.JacquetLanglands
  Langlands.HarmonicAnalysis

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- For a nonarchimedean local field `F` of characteristic zero, `0 < n` and a continuous
character `κ` of `F^×` that is trivial on the units (the elements of normalized absolute value
`1`) and satisfies `κ ^ n = 1`, there are a Schwartz–Bruhat function `f` on `GL_n(F)` with
vanishing constant terms and a nonempty open set `U ⊆ GL_n(F)` such that every `γ ∈ U` is regular
elliptic, `κ ∘ det` is trivial on the centralizer of `γ`, and the `κ`-orbital integral of `f`
at `γ` is nonzero for every Haar measure on `GL_n(F)`, every right-invariant Haar measure on the
centralizer and every compatible quotient measure. -/
def KappaUnramifiedCuspidalTestStatement.{u} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    ∀ (κ : Fˣ →* Circle), Continuous κ →
    (∀ x : Fˣ, LocalField.residueNormalizedAbsoluteValue F (x : F) = 1 → κ x = 1) →
    κ ^ n = 1 →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    ∃ f : SchwartzBruhat (GeneralLinear n F),
      HasVanishingConstantTerms (f : GeneralLinear n F → ℂ) ∧
      ∃ U : Set (GeneralLinear n F), IsOpen U ∧ U.Nonempty ∧
        ∀ γ ∈ U, IsRegularElliptic γ ∧
          (∀ c ∈ glCentralizer γ, κ (GeneralLinear.determinant c) = 1) ∧
          ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
            (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
            (νγ : Measure (LeftQuotient (glCentralizer γ))),
            IsCompatible (glCentralizer γ) μ μγ νγ →
              kappaOrbitalIntegral κ γ νγ (f : GeneralLinear n F → ℂ) ≠ 0

end Langlands.BaseChange
