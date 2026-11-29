import Langlands.BaseChange.DeterminantSlicePseudoCoefficientStatement

/-!
# The simple local trace formula for pseudo-coefficients normalized on determinant slices

`DeterminantSliceEllipticOrbitalCharacterStatement` asserts that, for a Schwartz–Bruhat
function `f` on `GL_n(F)` with clauses (a), (b) and (n) of
`DeterminantSlicePseudoCoefficientExistenceStatement` for an irreducible square-integrable `π`,
the orbital integral of `f` at a regular elliptic `γ` with `|det γ| = 1` is a positive multiple
of the complex conjugate of the character value of `π` at `γ`. This is the simple local trace
formula of Henniart–Lemaire 2011, II.4.10, Lemme 1, applied to the central average of `f`.
Statement only; not proved here. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

universe u uV

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The simple local trace formula for pseudo-coefficients normalized on determinant slices
(Henniart–Lemaire 2011, II.4.10, Lemme 1, with II.5.13 and II.5.14, Proposition 2, for `E = F`
and `σ = 1`). Let `F` be a nonarchimedean local field of characteristic zero and `0 < n`, with
`GL_n(F)` carrying its Borel σ-algebra. Let `π` be an irreducible admissible square-integrable
representation of `GL_n(F)` on a complex vector space `V`, with central character `χ`, and let
`μ` be a Haar measure on `GL_n(F)`. Let `f ∈ C^∞_c(GL_n(F))` satisfy clauses (a), (b) and (n) of
`DeterminantSlicePseudoCoefficientExistenceStatement`. Then for every regular elliptic `γ` with
`|det γ| = 1`, every right Haar measure `μγ` on the centralizer of `γ`, every compatible
quotient measure `νγ` and every value `θ` of the character of `π` at `γ`, there is a real
`c > 0` with `O_γ(f) = c · conj θ`. -/
def DeterminantSliceEllipticOrbitalCharacterStatement : Prop :=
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
        -- (a) `f` is a pseudo-coefficient of `π`
        IsPseudoCoefficient μ χ π hπ f →
        -- (b) the characters of properly induced representations vanish at `f`
        (∀ B : BlockShape n, 2 ≤ B.length →
          ∀ (X : Type uV) [AddCommGroup X] [Module ℂ X] (Ξ : Representation ℂ (B.Levi F) X),
            IsAdmissible Ξ → Ξ.IsIrreducible →
            ∀ h : IsAdmissible
                (Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))),
              Character.distribution μ
                (Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))) h f =
                0) →
        -- (n) normalization on determinant slices
        IsDeterminantSliceNormalized χ ⇑f →
        -- the orbital integrals in `G¹` are positive multiples of the conjugate character
        ∀ γ : GeneralLinear n F, IsRegularElliptic γ → determinantNorm F n γ = 1 →
          ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
            (νγ : Measure (LeftQuotient (glCentralizer γ))),
            IsCompatible (glCentralizer γ) μ μγ νγ →
            ∀ θ : ℂ, HasCharacterValue π hπ γ θ →
              ∃ c : ℝ, 0 < c ∧ orbitalIntegral γ νγ ⇑f = (c : ℂ) * star θ

end Langlands.BaseChange
