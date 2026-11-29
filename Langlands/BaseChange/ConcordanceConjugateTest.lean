import Langlands.BaseChange.OrbitalIntegral
import Langlands.Representation.Hecke.TestFunction

/-! # Conjugating the ordinary test in a concordant pair -/

noncomputable section

open MeasureTheory

namespace Langlands.BaseChange

open Langlands.TraceFormula Langlands.QuotientIntegration Langlands.HarmonicAnalysis

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

section Test

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Pull back the ordinary test by inner conjugation. -/
def conjugateOrdinaryTest (a : G) (f : SchwartzBruhat G) : SchwartzBruhat G :=
  Hecke.TestFunction.pullback ((Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)) f

@[simp] theorem conjugateOrdinaryTest_apply (a : G) (f : SchwartzBruhat G) (g : G) :
    conjugateOrdinaryTest a f g = f (a * g * a⁻¹) := rfl

/-- The support bound pulls back along the inner conjugation. -/
theorem conjugateOrdinaryTest_tsupport_subset (a : G) (f : SchwartzBruhat G) :
    tsupport (conjugateOrdinaryTest a f : G → ℂ) ⊆
      (fun g => a * g * a⁻¹) ⁻¹' tsupport (f : G → ℂ) := by
  apply closure_minimal _ ((isClosed_tsupport f).preimage
    ((continuous_const.mul continuous_id).mul continuous_const))
  intro g hg
  exact subset_tsupport _ (show f (a * g * a⁻¹) ≠ 0 from hg)

/-- Conjugating the test leaves unchanged which orbits meet its nonzero set. -/
theorem conjugateOrdinaryTest_nonzero_on_orbit_iff (a gamma : G) (f : SchwartzBruhat G) :
    (∃ x : G, conjugateOrdinaryTest a f (x⁻¹ * gamma * x) ≠ 0) ↔
      ∃ x : G, f (x⁻¹ * gamma * x) ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x * a⁻¹, ?_⟩
    rw [conjugateOrdinaryTest_apply] at hx
    convert hx using 2
    group
  · rintro ⟨x, hx⟩
    refine ⟨x * a, ?_⟩
    rw [conjugateOrdinaryTest_apply]
    convert hx using 2
    group

variable [MeasurableSpace G] [BorelSpace G]

/-- Right translation in the centralizer quotient leaves the ordinary
orbital integral unchanged when the test is conjugated. -/
theorem orbitalIntegral_conjugateOrdinaryTest (a gamma : G) (f : SchwartzBruhat G)
    (ambient : Measure G)
    (central : Measure (twistedCentralizer (MonoidHom.id G) gamma))
    [central.IsMulRightInvariant]
    (quotient : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) gamma)))
    (hCompatible : IsCompatible (twistedCentralizer (MonoidHom.id G) gamma) ambient central quotient) :
    orbitalIntegral gamma quotient (conjugateOrdinaryTest a f) = orbitalIntegral gamma quotient f := by
  let C := twistedCentralizer (MonoidHom.id G) gamma
  let translate := rightTranslate C a⁻¹
  let orbit := twistedOrbitFunction (MonoidHom.id G) gamma (f : G → ℂ)
  have hOrbit : twistedOrbitFunction (MonoidHom.id G) gamma (conjugateOrdinaryTest a f : G → ℂ) =
      orbit ∘ translate := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change conjugateOrdinaryTest a f (x⁻¹ * gamma * x) =
        f ((x * a⁻¹)⁻¹ * gamma * (x * a⁻¹))
      rw [conjugateOrdinaryTest_apply]
      group
  change (∫ q, twistedOrbitFunction (MonoidHom.id G) gamma
    (conjugateOrdinaryTest a f : G → ℂ) q ∂quotient) = ∫ q, orbit q ∂quotient
  rw [hOrbit]
  exact (hCompatible.right_invariant a⁻¹).integral_comp translate.measurableEmbedding orbit

end Test

/-- Ordinary conjugation of the lower test preserves concordance for the same
upper test and the same ambient measures. -/
def ConcordanceConjugateTestStatement : Prop :=
  ∀ (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (E : Type v) [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
    (sigma : E ≃ₐ[F] E) (degree rank : ℕ)
    [MeasurableSpace (GeneralLinear rank F)] [BorelSpace (GeneralLinear rank F)]
    [MeasurableSpace (GeneralLinear rank E)] [BorelSpace (GeneralLinear rank E)]
    (lowerHaar : Measure (GeneralLinear rank F)) (upperHaar : Measure (GeneralLinear rank E))
    (phi : GeneralLinear rank E → ℂ) (f : SchwartzBruhat (GeneralLinear rank F))
    (a : GeneralLinear rank F),
      AreConcordant sigma degree lowerHaar upperHaar phi f →
      AreConcordant sigma degree lowerHaar upperHaar phi (conjugateOrdinaryTest a f)

theorem concordanceConjugateTest : ConcordanceConjugateTestStatement.{u, v} := by
  intro F _ _ _ E _ _ _ _ sigma degree rank _ _ _ _ lowerHaar upperHaar phi f a hConcordance
  refine ⟨?_, ?_⟩
  · intro gamma hRegular hNotNorm central _ _ quotient hCompatible
    exact (orbitalIntegral_conjugateOrdinaryTest a gamma f lowerHaar central quotient hCompatible).trans
      (hConcordance.1 gamma hRegular hNotNorm central quotient hCompatible)
  · intro delta gamma hAssociated hRegular upperCentral _ _ lowerCentral _ _
      upperQuotient lowerQuotient hUpperCompatible hLowerCompatible hMeasures
    exact (hConcordance.2 delta gamma hAssociated hRegular upperCentral lowerCentral
      upperQuotient lowerQuotient hUpperCompatible hLowerCompatible hMeasures).trans
      (orbitalIntegral_conjugateOrdinaryTest a gamma f lowerHaar lowerCentral
        lowerQuotient hLowerCompatible).symm

end Langlands.BaseChange
