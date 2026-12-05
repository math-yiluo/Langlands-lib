import Langlands.BaseChange.KappaUnramifiedCuspidalTestStatement
import Langlands.BaseChange.ResidualTraceOrbital
import Langlands.Representation.AffineGeneric.Kloosterman
import Langlands.Representation.FiniteGeneralLinear.CuspidalExistence
import Langlands.FieldTheory.IrreduciblePolynomialLabels
import Langlands.BushnellKutzko.SplitStratumBlocks

/-!
# Proof: a cusp form with nonvanishing `κ`-orbital integrals for unramified `κ`

The residual trace test function `f = 1_V · χ(res(ϖ⁻¹ (tr x − tr γ₀)))` proves
`KappaUnramifiedCuspidalTestStatement`, with `U = V`. Here `V = γ₀ + 𝔭 M_n(𝒪)` is the residual
neighbourhood, `ϖ` is a uniformizer and `χ` a nontrivial additive character of the residue
field. The matrix `γ₀` is an integral lift of an element of `GL_n` of the residue field with
irreducible characteristic polynomial.
See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Langlands.QuotientIntegration Langlands.JacquetLanglands
  Langlands.HarmonicAnalysis ValuativeRel AffineGeneric IntegralMatrixReduction ResidualTrace
  _root_.Polynomial

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

/-- **`KappaUnramifiedCuspidalTestStatement`.** -/
theorem kappaUnramifiedCuspidalTest : KappaUnramifiedCuspidalTestStatement.{u} := by
  intro F _ _ _ _ _ n hn κ _ hκu hκn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let _ : MeasurableSpace (GeneralLinear (m + 1) F) := borel _
  have _ : BorelSpace (GeneralLinear (m + 1) F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F (m + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m + 1)
  obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement F
  let := Fintype.ofFinite (Residue F)
  classical
  obtain ⟨χ, hχ⟩ := exists_addChar_ne_one (k := Residue F)
  obtain ⟨P, hP⟩ := FiniteGeneralLinear.irreduciblePolynomialLabels_nonempty (k := Residue F) hn
  obtain ⟨hPm, hPirr, hPdeg, hPX⟩ := FieldTheory.mem_irreduciblePolynomialLabels_iff.mp hP
  obtain ⟨g, hg⟩ := exists_generalLinear_charpoly_eq P hPm hPdeg
    (BushnellKutzko.SplitBlocks.coeff_zero_ne_zero_of_irreducible hPm hPirr hPX)
  choose lift hlift using fun i j =>
    exists_resOf_eq ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) (Residue F)) i j)
  let γ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F := Matrix.of lift
  have hγ₀ : IsIntegralMatrix γ₀ := fun i j => (hlift i j).1
  have hred : reduce γ₀ = (g : Matrix (Fin (m + 1)) (Fin (m + 1)) (Residue F)) := by
    ext i j
    exact (hlift i j).2
  have hdet : (reduce γ₀).det ≠ 0 := by
    rw [hred]
    exact Matrix.GeneralLinearGroup.det_ne_zero g
  have hirr : Irreducible (reduce γ₀).charpoly := by
    rw [hred, hg]
    exact hPirr
  have hdet₀ : γ₀.det ≠ 0 := by
    intro h0
    have hv := valuation_det_eq_one hγ₀ hdet
    rw [h0, Valuation.map_zero] at hv
    exact zero_ne_one hv
  refine ⟨⟨testFunction γ₀ ϖ χ, isLocallyConstant_testFunction ϖ χ,
      hasCompactSupport_testFunction ϖ χ hγ₀ hdet⟩,
    hasVanishingConstantTerms_testFunction hϖ hχ hγ₀ hdet hirr, residualNbhd γ₀,
    isOpen_residualNbhd, ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero γ₀ hdet₀, ?_⟩, ?_⟩
  · intro i j
    change ValuativeRel.valuation F ((γ₀ - γ₀) i j) < 1
    rw [sub_self, Matrix.zero_apply, Valuation.map_zero]
    exact zero_lt_one
  · intro γ hγ
    refine ⟨isRegularElliptic_of_mem hγ₀ hirr hγ, kappa_det_centralizer hκu hκn hγ₀ hirr hγ, ?_⟩
    intro μ _ μγ _ _ νγ hcompat
    exact kappaOrbitalIntegral_testFunction_ne_zero ϖ hκu hκn χ hγ₀ hdet hirr hγ μ μγ νγ hcompat

end Langlands.BaseChange
