import Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceStatement
import Langlands.BaseChange.EllipticPseudoCoefficientCentralAverage
import Langlands.BaseChange.EllipticHeckeOrbitalLocalConstancyProof
import Langlands.BaseChange.CuspidalPseudoCoefficientExistenceReduction
import Langlands.BaseChange.ProperInducedVanishingOrbital
import Langlands.BaseChange.ProperInducedVanishingOrbitalUntwisted
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.BaseChange.TwistedTracePaleyWiener
import Langlands.BaseChange.EllipticOrbitalCoefficientProof

/-!
# Pseudo-coefficients with known elliptic orbital integrals: a reduction

For a nonarchimedean local field `F` of characteristic zero, the module proves
`EllipticOrbitalPseudoCoefficientExistenceStatement` from four statements: the twisted trace
Paley–Wiener theorem (`TwistedTracePaleyWienerStatement`, used at `E = F`, `σ = 1`), which
gives a pseudo-coefficient killing the properly induced characters; the orbital integral
formula for elliptic coefficients and the elliptic part of the trace of a square-integrable
coefficient (`EllipticOrbitalCoefficientStatement`, `EllipticCoefficientTraceStatement`), which
give elliptic character orthogonality; and the expansion of elliptic orbital integrals in
discrete series characters (`EllipticSupportedOrbitalCharacterExpansionStatement`). The local
constancy of orbital integrals modulo the centre is the proved
`ellipticHeckeOrbitalLocalConstancy`. The corollary
`ellipticOrbitalPseudoCoefficientExistence_of_trace_of_expansion` inserts the proved
`twistedTracePaleyWiener` and `ellipticOrbitalCoefficient`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula

universe u uV

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- **Existence of a pseudo-coefficient with known elliptic orbital integrals, from four
statements.** The twisted trace Paley–Wiener theorem, the orbital integral formula for elliptic
coefficients, the elliptic part of the trace of a square-integrable coefficient and the
expansion of elliptic orbital integrals in discrete series characters imply
`EllipticOrbitalPseudoCoefficientExistenceStatement`. -/
theorem ellipticOrbitalPseudoCoefficientExistence_of_statements
    (hPW : TwistedTracePaleyWienerStatement.{u, u, uV})
    (hE : EllipticOrbitalCoefficientStatement.{u, uV})
    (hS : EllipticCoefficientTraceStatement.{u, uV})
    (hCOMP : EllipticSupportedOrbitalCharacterExpansionStatement.{u, uV}) :
    EllipticOrbitalPseudoCoefficientExistenceStatement.{u, uV} := by
  intro F _ _ _ _ _ n hn
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let _ := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  intro V _ _ π hπ hirr hsq χ hχπ μ _
  -- a pseudo-coefficient killing the properly induced characters
  obtain ⟨f, hf, hb⟩ :=
    exists_pseudoCoefficient_properInducedCharacter_eq_zero hPW F n hn V π hπ hirr hsq χ hχπ μ
  -- its orbital integrals vanish off the elliptic set
  have hfE : OrbitalIntegralsVanishOffElliptic μ (f : GeneralLinear n F → ℂ) :=
    orbitalIntegralsVanishOffElliptic_of_properInducedVanishing
      properInducedVanishingOrbital.{u, u, uV} F n hn μ f
      (fun B hB X _ _ Ξ hΞ hiΞ _ h => hb B hB X Ξ hΞ hiΞ h)
  refine ⟨f, hf, ?_⟩
  intro μZ _ γ hγ μγ _ _ νγ hνγ θ hθ
  -- measures on the centre and on `Z \ G`
  have hZc : IsClosed (Subgroup.center (GeneralLinear n F) : Set (GeneralLinear n F)) :=
    isClosed_center
  have : LocallyCompactSpace (Subgroup.center (GeneralLinear n F)) := hZc.locallyCompactSpace
  have : SecondCountableTopology (Subgroup.center (GeneralLinear n F)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : μZ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μZ
  have : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant F n μ
  have : μZ.IsMulRightInvariant := ⟨fun z => by
    have heq : (· * z) = (z * ·) :=
      funext fun s => Subtype.ext (Subgroup.mem_center_iff.mp z.property s.val)
    rw [heq, map_mul_left_eq_self]⟩
  obtain ⟨νZ, hνZ⟩ := compatibleMeasureExists (Subgroup.center (GeneralLinear n F)) hZc μ μZ
  set μQ := Measure.map (Induction.quotientInversion (Subgroup.center (GeneralLinear n F))) νZ
    with hμQ
  have : μQ.IsHaarMeasure := hνZ.isHaarMeasure_map_quotientInversion
  have : μQ.IsInvInvariant := centralQuotient_isInvInvariant F n μQ
  -- the central character is continuous
  obtain ⟨-, hχker⟩ := centralCharacter_unitary_of_isSquareIntegrable F n π hirr hsq χ hχπ
  have hχc := continuous_centralCharacter_of_isOpen_ker χ hχker
  -- the central orbital average of `f` at `γ` is `conj θ`
  have hcore := centralOrbitalAverage_eq_star_of_isPseudoCoefficient hE hS
    ellipticHeckeOrbitalLocalConstancy.{u} hCOMP F n hn μ μZ νZ hνZ π hπ hirr hsq χ hχπ f hf hfE
    γ hγ θ hθ
  -- and is a positive multiple of the `χ`-weighted central average of orbital integrals
  obtain ⟨m, hm, hmeq⟩ := exists_mass_mul_centralOrbitalIntegral_eq F n hn μ μZ νZ hνZ χ hχc
    (f : GeneralLinear n F → ℂ) f.continuous f.hasCompactSupport γ hγ μγ νγ hνγ
  refine ⟨m⁻¹, inv_pos.2 hm, ?_⟩
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  rw [← hcore, ← hmeq, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]

/-- **Existence of a pseudo-coefficient with known elliptic orbital integrals, from two
statements.** With the proved twisted trace Paley–Wiener theorem (`twistedTracePaleyWiener`)
and the proved orbital integral formula for elliptic coefficients (`ellipticOrbitalCoefficient`),
the elliptic part of the trace of a square-integrable coefficient and the expansion of elliptic
orbital integrals in discrete series characters imply
`EllipticOrbitalPseudoCoefficientExistenceStatement`. -/
theorem ellipticOrbitalPseudoCoefficientExistence_of_trace_of_expansion
    (hS : EllipticCoefficientTraceStatement.{u, uV})
    (hCOMP : EllipticSupportedOrbitalCharacterExpansionStatement.{u, uV}) :
    EllipticOrbitalPseudoCoefficientExistenceStatement.{u, uV} :=
  ellipticOrbitalPseudoCoefficientExistence_of_statements twistedTracePaleyWiener.{u, u, uV}
    ellipticOrbitalCoefficient.{u, uV} hS hCOMP

end Langlands.BaseChange
