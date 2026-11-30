import Langlands.BaseChange.EllipticOrbitalIntegral
import Langlands.BaseChange.PseudoCoefficient
import Langlands.Group.GL.LocalFieldTopology
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.JacquetLanglands.LocalCharacter

/-!
# A pseudo-coefficient of a discrete series of `GL_n(F)` with known elliptic orbital integrals

`EllipticOrbitalPseudoCoefficientExistenceStatement` asserts that every irreducible
square-integrable representation `π` of `GL_n(F)` with central character `χ` has, for every
Haar measure, a compactly supported pseudo-coefficient `f` whose `χ`-weighted central averages
of orbital integrals at the regular elliptic elements are positive multiples of the complex
conjugate of the character of `π` (Henniart–Lemaire 2011, II.5.13, Proposition, II.5.14,
Proposition 2 (2), and II.4.10, Lemme 1; Kazhdan 1986, Theorem K, for a group with compact
centre). Statement only; not proved here. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

universe u uV

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Existence of a pseudo-coefficient with known elliptic orbital integrals (Henniart–Lemaire
2011, II.5.13, Proposition, II.5.14, Proposition 2 (2), and II.4.10, Lemme 1, for `E = F` and
`σ = 1`, applied to the central average; Kazhdan 1986, Theorem K, for a group with compact
centre). Let `F` be a nonarchimedean local field of characteristic zero and
`0 < n`, with `GL_n(F)` carrying its Borel σ-algebra. Let `π` be an irreducible admissible
square-integrable representation of `GL_n(F)` on a complex vector space `V`, with central
character `χ`, and let `μ` be a Haar measure on `GL_n(F)`. Then there is
`f ∈ C^∞_c(GL_n(F))`, a pseudo-coefficient of `π` with central character `χ` relative to `μ`,
such that for every Haar measure `μZ` on the centre `Z`, every regular elliptic `γ`, every
right Haar measure `μγ` on the centralizer of `γ`, every compatible quotient measure `νγ` and
every value `θ` of the character of `π` at `γ`, there is a real `c > 0` with
`∫_Z χ(z) O_γ(f(z ·)) dμZ(z) = c · conj θ`. -/
def EllipticOrbitalPseudoCoefficientExistenceStatement : Prop :=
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
      ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure],
        ∃ f : SchwartzBruhat (GeneralLinear n F),
          -- `f` is a pseudo-coefficient of `π`
          IsPseudoCoefficient μ χ π hπ f ∧
          -- the `χ`-weighted central average of its orbital integrals at a regular elliptic `γ`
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
