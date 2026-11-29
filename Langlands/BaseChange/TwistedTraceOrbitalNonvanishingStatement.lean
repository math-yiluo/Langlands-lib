import Langlands.BaseChange.OrbitalIntegral
import Langlands.BaseChange.TwistedCharacter
import Mathlib.RepresentationTheory.Irreducible

/-!
# A nonzero twisted trace forces nonzero σ-orbital integrals on an open set

The statement that, for a cyclic algebra `E` over a nonarchimedean local field `F` of
characteristic zero, an irreducible admissible representation `τ` of `GL_n(E)`, an isomorphism `A`
of `τ` onto `τ^σ` and a Schwartz–Bruhat function `φ` with `tr(τ(φ) ∘ A) ≠ 0`, the σ-orbital
integrals of `φ` are nonzero at every point of some nonempty open set of σ-regular elements, for
every left and right invariant Haar measure on the σ-centralizer and every compatible quotient
measure. It is the local nonvanishing input of the twisted globalizations of Henniart–Lemaire
2011, II.6.16, and Arthur–Clozel 1989, Chapter 1, §6.3 (b) and the proof of Proposition 2.7;
derived content. This file states the proposition and does not prove it. See the paired
Markdown.
-/

namespace Langlands.BaseChange

open MeasureTheory Langlands.JacquetLanglands Langlands.HarmonicAnalysis
open Langlands.QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- For a nonarchimedean local field `F` of characteristic zero, a cyclic `F`-algebra `E` of group
`⟨σ⟩` of order `l` with its module topology, and `n : ℕ`: for every irreducible admissible
representation `τ` of `GL_n(E)` on a complex vector space `W : Type uW`, every isomorphism `A` of
`τ` onto `τ^σ`, every Haar measure `μ` on `GL_n(E)` (Borel σ-algebra) and every Schwartz–Bruhat
function `φ` with `tr(τ(φ) ∘ A) ≠ 0`, there is a nonempty open set `U ⊆ GL_n(E)` of σ-regular
elements such that at every `δ ∈ U`, for every left and right invariant Haar measure `μδ` on the
σ-centralizer `G^σ_δ(F)` and every quotient measure `νδ` on `G^σ_δ(F) \ GL_n(E)` compatible with
`μ` and `μδ`,
the σ-orbital integral `∫ φ(x⁻¹ δ x^σ) dνδ(x)` is nonzero. -/
def TwistedTraceOrbitalNonvanishingStatement.{u, v, uW} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v) [CommRing E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ),
    (hE : IsCyclicAlgebra σ l) →
    haveI : Module.Finite F E := hE.1
    haveI := generalLinear_t2Space_of_finite F E n
    haveI := generalLinear_locallyCompactSpace_of_finite F E n
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F E n
    letI : MeasurableSpace (GeneralLinear n E) := borel _
    haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
    ∀ {W : Type uW} [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear n E) W) (hτ : IsAdmissible τ), τ.IsIrreducible →
      ∀ (A : SigmaIntertwiner σ n τ) (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
        (φ : SchwartzBruhat (GeneralLinear n E)),
        twistedDistribution μ τ hτ A.toLinearMap φ ≠ 0 →
        ∃ U : Set (GeneralLinear n E), IsOpen U ∧ U.Nonempty ∧
          ∀ δ ∈ U, IsSigmaRegular σ l δ ∧
            ∀ (μδ : Measure (sigmaCentralizer σ n δ)) [μδ.IsHaarMeasure]
              [μδ.IsMulRightInvariant] (νδ : Measure (LeftQuotient (sigmaCentralizer σ n δ))),
              IsCompatible (sigmaCentralizer σ n δ) μ μδ νδ →
                sigmaOrbitalIntegral σ n δ νδ ⇑φ ≠ 0

end Langlands.BaseChange
