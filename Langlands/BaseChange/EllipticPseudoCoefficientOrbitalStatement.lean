import Langlands.BaseChange.EllipticOrbitalIntegral
import Langlands.BaseChange.PseudoCoefficient
import Langlands.Group.GL.LocalFieldTopology
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.JacquetLanglands.LocalCharacter

/-!
# Elliptic orbital integrals of an elliptic pseudo-coefficient of `GL_n(F)`

`EllipticPseudoCoefficientOrbitalStatement` asserts that for a compactly supported
pseudo-coefficient `f` of an irreducible square-integrable representation `π` of `GL_n(F)`
with central character `χ`, whose orbital integrals vanish off the elliptic set, the
`χ`-weighted central average of the orbital integrals of `f` at a regular elliptic `γ` is a
positive multiple of the complex conjugate of the character value of `π` at `γ`. This is the
simple local trace formula of Henniart–Lemaire 2011, II.4.10, Lemme 1 (Kazhdan 1986,
Theorem K (b)), applied to the central average of `f`. Statement only; not proved here. See
the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

universe u uV

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Elliptic orbital integrals of an elliptic pseudo-coefficient (Henniart–Lemaire 2011,
II.4.10, Lemme 1, with II.5.13, for `E = F` and `σ = 1`; Kazhdan 1986, Theorem K (b)). Let `F`
be a nonarchimedean local field of characteristic zero and `0 < n`, with `GL_n(F)` carrying its
Borel σ-algebra. Let `π` be an irreducible admissible square-integrable representation of
`GL_n(F)` on a complex vector space `V`, with central character `χ`, let `μ` be a Haar measure
on `GL_n(F)`, and let `f ∈ C^∞_c(GL_n(F))` be a pseudo-coefficient of `π` with central
character `χ` whose orbital integrals vanish at the regular semisimple elements that are not
regular elliptic. Then for every Haar measure `μZ` on the centre `Z` of `GL_n(F)`, every
regular elliptic `γ`, every right Haar measure `μγ` on the centralizer of `γ`, every compatible
quotient measure `νγ` and every value `θ` of the character of `π` at `γ`, there is a real
`c > 0` with `∫_Z χ(z) O_γ(f(z ·)) dμZ(z) = c · conj θ`. -/
def EllipticPseudoCoefficientOrbitalStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ),
    0 < n →
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear n F) V)
      (hπ : IsAdmissible π), π.IsIrreducible → IsSquareIntegrable π →
      ∀ χ : Subgroup.center (GeneralLinear n F) →* ℂˣ, HasCentralCharacterRep π χ →
      ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] (f : SchwartzBruhat (GeneralLinear n F)),
        -- `f` is a pseudo-coefficient of `π`
        IsPseudoCoefficient μ χ π hπ f →
        -- the orbital integrals of `f` vanish off the elliptic set
        OrbitalIntegralsVanishOffElliptic μ ⇑f →
        -- the `χ`-weighted central average of the orbital integrals at a regular elliptic `γ`
        ∀ (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
          (γ : GeneralLinear n F), IsRegularElliptic γ →
          ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
            (νγ : Measure (LeftQuotient (glCentralizer γ))),
            IsCompatible (glCentralizer γ) μ μγ νγ →
            ∀ θ : ℂ, HasCharacterValue π hπ γ θ →
              ∃ c : ℝ, 0 < c ∧
                ∫ z, (χ z : ℂ) * orbitalIntegral γ νγ (fun x => f (z.val * x)) ∂μZ =
                  (c : ℂ) * star θ

end Langlands.BaseChange
