import Langlands.BaseChange.KappaLift
import Langlands.BaseChange.PseudoCoefficient
import Langlands.ClassFieldTheory.Local.Norms

/-!
# Statement: nonvanishing of `κ`-orbital integrals near a regular element of `GL_m(E)`

Let `F` be a nonarchimedean local field of characteristic zero, `E` a nonarchimedean local
field that is a finite-dimensional `F`-algebra, `b` an `F`-basis of `E` of size `d`, and `κ` a
continuous character of `F^×` whose kernel is the norm subgroup of `E`. Let `φ` be a
Schwartz–Bruhat function on `GL_{md}(F)` and `h₀ ∈ GL_m(E)` an element whose image under
`restrictionEmbedding b m` is regular semisimple. If the `κ`-orbital integral of `φ` at that
image is nonzero for one choice of compatible measures, then there is an open neighbourhood `U`
of `h₀` in `GL_m(E)` such that, for every `h ∈ U`, the image of `h` is regular semisimple and
the `κ`-orbital integral of `φ` at it is nonzero for every choice of compatible measures. This
is the local constancy of orbital integrals on the regular semisimple set (Harish-Chandra), in
the `κ`-weighted form needed when the argument of Deligne–Kazhdan–Vignéras (1984), A.2.c, is
adapted to the elements of `GL_m(E)`, as Waldspurger (1991), Lemme III.1, proposes. Statement
only; not proved here. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Langlands.QuotientIntegration Langlands.JacquetLanglands
  Langlands.HarmonicAnalysis

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Let `F` be a nonarchimedean local field of characteristic zero, `E` a nonarchimedean local
field that is a finite-dimensional `F`-algebra with its module topology, `b` an `F`-basis of
`E` indexed by `Fin d`, `m` a natural number and `κ : F^× → S¹` a continuous character with
kernel `LocalClassField.normSubgroup F E`. Give `GL_{md}(F)` its Borel σ-algebra. Let `φ` be a
Schwartz–Bruhat function on `GL_{md}(F)` and `h₀ ∈ GL_m(E)` with
`restrictionEmbedding b m h₀` regular semisimple. If, for some Haar measure `μ` on
`GL_{md}(F)`, some right-invariant Haar measure `μ₀` on the centralizer of
`restrictionEmbedding b m h₀` and some quotient measure `ν₀` compatible with them, the
`κ`-orbital integral `kappaOrbitalIntegral κ (restrictionEmbedding b m h₀) ν₀ φ` is nonzero,
then there is an open set `U ∋ h₀` of `GL_m(E)` such that for every `h ∈ U`,
`restrictionEmbedding b m h` is regular semisimple and
`kappaOrbitalIntegral κ (restrictionEmbedding b m h) νh φ ≠ 0` for every Haar measure `μ'` on
`GL_{md}(F)`, every right-invariant Haar measure `μh` on the centralizer and every quotient
measure `νh` compatible with `μ'` and `μh`. -/
def KappaRestrictionOrbitalLocalNonvanishingStatement.{u, v} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (d m : ℕ) (b : Module.Basis (Fin d) F E)
    (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
    letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
    haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
    ∀ (φ : SchwartzBruhat (GeneralLinear (m * d) F)) (h₀ : GeneralLinear m E),
      IsRegularSemisimple (restrictionEmbedding b m h₀) →
      ∀ (μ : Measure (GeneralLinear (m * d) F)) [μ.IsHaarMeasure]
        (μ₀ : Measure (glCentralizer (restrictionEmbedding b m h₀))) [μ₀.IsHaarMeasure]
        [μ₀.IsMulRightInvariant]
        (ν₀ : Measure (LeftQuotient (glCentralizer (restrictionEmbedding b m h₀)))),
        IsCompatible (glCentralizer (restrictionEmbedding b m h₀)) μ μ₀ ν₀ →
        kappaOrbitalIntegral κ (restrictionEmbedding b m h₀) ν₀
            (φ : GeneralLinear (m * d) F → ℂ) ≠ 0 →
        ∃ U : Set (GeneralLinear m E), IsOpen U ∧ h₀ ∈ U ∧
          ∀ h ∈ U, IsRegularSemisimple (restrictionEmbedding b m h) ∧
            ∀ (μ' : Measure (GeneralLinear (m * d) F)) [μ'.IsHaarMeasure]
              (μh : Measure (glCentralizer (restrictionEmbedding b m h))) [μh.IsHaarMeasure]
              [μh.IsMulRightInvariant]
              (νh : Measure (LeftQuotient (glCentralizer (restrictionEmbedding b m h)))),
              IsCompatible (glCentralizer (restrictionEmbedding b m h)) μ' μh νh →
                kappaOrbitalIntegral κ (restrictionEmbedding b m h) νh
                  (φ : GeneralLinear (m * d) F → ℂ) ≠ 0

end Langlands.BaseChange
