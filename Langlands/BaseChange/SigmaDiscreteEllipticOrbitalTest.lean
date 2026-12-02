import Langlands.BaseChange.ProperInducedVanishingOrbital
import Langlands.BaseChange.SigmaDiscreteEllipticOrbitalTestReduction
import Langlands.BaseChange.TwistedPaleyWienerLeviReduction
import Langlands.BaseChange.TwistedProperInducedPseudoCoefficient
import Langlands.BaseChange.TwistedPseudoCoefficientSpectrumSplitting
import Langlands.BaseChange.TwistedLeviJacquetDescentProof
import Langlands.BaseChange.TwistedLeviDiscretePaleyWienerProof

/-!
# σ-elliptic orbital test functions for σ-discrete series

`sigmaDiscreteEllipticOrbitalTest` proves `SigmaDiscreteEllipticOrbitalTestStatement` at all
three universe parameters (Henniart–Lemaire 2011, II.5.13 and II.5.14, Proposition 2;
Arthur–Clozel 1989, Chapter 1, Corollary 2.10 and Lemma 2.12 (ii)). Given a σ-discrete series
`τ` of `GL_{r+1}(E)` and a σ-intertwiner `A`, there is a compactly supported test function whose
σ-orbital integrals vanish at the σ-regular elements that are not σ-elliptic and whose twisted
trace at `(τ, A)` is nonzero.

The twisted trace Paley–Wiener theorem, obtained from the Jacquet descent identity and the
discrete case on Levi products, gives a test function with twisted trace one at `(τ, A)`.
Its twisted trace is zero for every σ-intertwiner of each irreducible admissible representation
obtained by unnormalized smooth induction from an irreducible admissible σ-stable
representation of a proper standard Levi subgroup. The descent theorem
`properInducedVanishingOrbital` turns this spectral vanishing into vanishing of the
σ-orbital integrals off the σ-elliptic set. See the paired Markdown.
-/

namespace Langlands.BaseChange

open GeneralLinear MeasureTheory

universe u v uW

/-- The twisted trace Paley–Wiener theorem gives, for every σ-discrete series of
`GL_{r+1}(E)` with its given σ-intertwiner, a test function with twisted trace one. Its
twisted trace is zero for every σ-intertwiner of each irreducible admissible representation
obtained by unnormalized smooth induction from an irreducible admissible σ-stable
representation of a proper standard Levi subgroup. -/
private theorem sigmaDiscreteProperInducedVanishingTest_of_tracePaleyWiener
    (hPW : TwistedTracePaleyWienerStatement.{u, v, uW}) :
    SigmaDiscreteProperInducedVanishingTestStatement.{u, v, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l r hE
  let : Module.Finite F E := hE.1
  let := generalLinear_t2Space_of_finite F E (r + 1)
  let := generalLinear_locallyCompactSpace_of_finite F E (r + 1)
  let := generalLinear_totallyDisconnectedSpace_of_finite F E (r + 1)
  let : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  let : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  intro W _ _ τ hτ hdisc A μ _
  -- A σ-discrete series is tempered modulo the centre, so it has a central character.
  obtain ⟨χ, hχ⟩ : ∃ χ, HasCentralCharacterRep τ χ := by
    let : MeasurableSpace (GeneralLinear (r + 1) E ⧸
      Subgroup.center (GeneralLinear (r + 1) E)) := borel _
    let : BorelSpace (GeneralLinear (r + 1) E ⧸
      Subgroup.center (GeneralLinear (r + 1) E)) := ⟨rfl⟩
    obtain ⟨-, c, -⟩ := hdisc.2.2.1 (Measure.haarMeasure (Classical.arbitrary _))
    exact ⟨c.character, c.acts⟩
  obtain ⟨φ, hpseudo, hproper⟩ :=
    twistedProperInducedPseudoCoefficientExistence_of_spectrumSplitting
      hPW twistedPseudoCoefficientSpectrumSplitting
      F E σ l hE (r + 1) (Nat.succ_pos r) W τ hτ hdisc χ hχ A μ
  exact ⟨φ, hpseudo.2.1.trans_ne one_ne_zero, hproper⟩

/-- The twisted trace Paley–Wiener theorem for `GL_n(E)` gives the σ-elliptic orbital test
function: its spectral test function has vanishing σ-orbital integrals off the σ-elliptic set
by `properInducedVanishingOrbital`. -/
theorem sigmaDiscreteEllipticOrbitalTest_of_twistedTracePaleyWiener
    (hPW : TwistedTracePaleyWienerStatement.{u, v, uW}) :
    SigmaDiscreteEllipticOrbitalTestStatement.{u, v, uW} :=
  sigmaDiscreteEllipticOrbitalTestReduction
    (sigmaDiscreteProperInducedVanishingTest_of_tracePaleyWiener hPW)
    properInducedVanishingOrbital

/-- **σ-elliptic orbital test functions for σ-discrete series** (Henniart–Lemaire 2011,
II.5.13 and II.5.14, Proposition 2; Arthur–Clozel 1989, Chapter 1, Corollary 2.10 and
Lemma 2.12 (ii)): for every σ-discrete series `τ` of `GL_{r+1}(E)`, every isomorphism `A` of `τ`
onto `τ^σ` and every Haar measure `μ`, some test function has σ-orbital integrals vanishing at
every σ-regular element that is not σ-elliptic and nonzero twisted trace `tr(τ(φ) ∘ A)`. -/
theorem sigmaDiscreteEllipticOrbitalTest :
    SigmaDiscreteEllipticOrbitalTestStatement.{u, v, uW} :=
  sigmaDiscreteEllipticOrbitalTest_of_twistedTracePaleyWiener
    (TwistedLeviPaleyWiener.twistedTracePaleyWiener_of_jacquetDescent_discrete
      TwistedLeviPaleyWiener.twistedLeviJacquetDescent.{u, v, uW}
      TwistedLeviPaleyWiener.twistedLeviDiscretePaleyWiener.{u, v, uW})

end Langlands.BaseChange
