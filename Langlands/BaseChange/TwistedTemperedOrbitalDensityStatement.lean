import Langlands.BaseChange.OrbitalIntegral
import Langlands.BaseChange.PseudoCoefficient
import Langlands.BaseChange.TwistedCharacter

/-!
# Irreducible tempered twisted traces detect σ-regular orbital integrals

The statement that, for a cyclic field extension `E/F` of nonarchimedean local fields of
characteristic zero with generator `σ` and `0 < n`, a Schwartz–Bruhat function `φ` on
`GL_n(E)` whose twisted traces `tr(π(φ) ∘ A)` vanish for every irreducible admissible tempered
representation `π` of `GL_n(E)` and every isomorphism `A` of `π` onto `π^σ` has vanishing
σ-orbital integrals at every σ-regular element of `GL_n(E)`. This is Arthur–Clozel 1989,
Chapter 1, Proposition 2.7 (printed pp. 15–17), in the nonarchimedean characteristic-zero
setting of its §2.1 (printed p. 10); Henniart–Lemaire 2011, II.5.14, Proposition 1 (2)
(printed p. 114) is the version with a fixed central character. Statement only; not proved
here. See the paired Markdown.
-/

namespace Langlands.BaseChange

open MeasureTheory Langlands.QuotientIntegration Langlands.JacquetLanglands
  Langlands.HarmonicAnalysis

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- For a nonarchimedean local field `F` of characteristic zero, a field `E` that is a cyclic
`F`-algebra of group `⟨σ⟩` of order `l` with its module topology, and `0 < n`: for every Haar
measure `μ` on `GL_n(E)` (Borel σ-algebra) and every Schwartz–Bruhat function `φ` on `GL_n(E)`
such that `tr(π(φ) ∘ A) = 0` for every irreducible admissible tempered representation `π` of
`GL_n(E)` on a complex vector space in `Type uW`, every admissibility proof and every
isomorphism `A` of `π` onto `π^σ`, the σ-orbital integral of `φ` at every σ-regular `δ`
vanishes, for every right Haar measure on the σ-centralizer of `δ` and every quotient measure
compatible with it and with `μ` (Arthur–Clozel 1989, Chapter 1, Proposition 2.7;
Henniart–Lemaire 2011, II.5.14, Proposition 1 (2), with a fixed central character). -/
def TwistedTemperedOrbitalDensityStatement.{u, v, uW} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v) [Field E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ),
    (hE : IsCyclicAlgebra σ l) → 0 < n →
    haveI : Module.Finite F E := hE.1
    haveI := generalLinear_t2Space_of_finite F E n
    haveI := generalLinear_locallyCompactSpace_of_finite F E n
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F E n
    letI : MeasurableSpace (GeneralLinear n E) := borel _
    haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
      (φ : SchwartzBruhat (GeneralLinear n E)),
      (∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ (GeneralLinear n E) W) (hπ : IsAdmissible π),
        π.IsIrreducible → IsTemperedRep π →
          ∀ A : SigmaIntertwiner σ n π, twistedDistribution μ π hπ A.toLinearMap φ = 0) →
      ∀ δ : GeneralLinear n E, IsSigmaRegular σ l δ →
        ∀ (μδ : Measure (sigmaCentralizer σ n δ)) [μδ.IsHaarMeasure] [μδ.IsMulRightInvariant]
          (νδ : Measure (LeftQuotient (sigmaCentralizer σ n δ))),
          IsCompatible (sigmaCentralizer σ n δ) μ μδ νδ →
            sigmaOrbitalIntegral σ n δ νδ (φ : GeneralLinear n E → ℂ) = 0

end Langlands.BaseChange
