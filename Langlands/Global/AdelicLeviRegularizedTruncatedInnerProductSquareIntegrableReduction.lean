import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductSquareIntegrableContinuation
import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductSquareIntegrableStatement
import Langlands.Global.AdelicLeviTwistedPairingSquareIntegrableValueStatement
import Langlands.Global.AdelicLeviTwistedPairingParameterTwist

/-! # The regularized Levi integral of square-integrable forms: a reduction

The theorem `leviRegularizedTruncatedInnerProductSquareIntegrable_of_value` derives
`LeviRegularizedTruncatedInnerProductSquareIntegrableStatement` (Lapid 2011, §5.2, p.320: the
regularized Levi integral of the twisted forms `φ_λ`, `ψ_{λ'}` at `ω = 0` is the inner product
`(φ, ψ)_Q`) from three propositions: `RegularizedTruncatedInnerProductPolyExpStatement` (Lapid's
Lemma 5 (2)), `LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement` (absolute
convergence of the Levi integral near `ω = 0`) and
`LeviTwistedTruncatedInnerProductSquareIntegrableValueStatement` (its value at `ω = 0`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **The regularized Levi integral of square-integrable forms is their inner product**, from
`RegularizedTruncatedInnerProductPolyExpStatement`,
`LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement` and
`LeviTwistedTruncatedInnerProductSquareIntegrableValueStatement`. -/
theorem leviRegularizedTruncatedInnerProductSquareIntegrable_of_value
    (hPE : RegularizedTruncatedInnerProductPolyExpStatement)
    (hS1 : LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement)
    (hS2 : LeviTwistedTruncatedInnerProductSquareIntegrableValueStatement) :
    LeviRegularizedTruncatedInnerProductSquareIntegrableStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro D hρ K hKmax hK₀ hK hpos N d rho hsmooth hcalc hrho
  obtain ⟨c₁, h₁⟩ := exists_hasRegularizedLeviTruncatedInnerProduct_of_squareIntegrable hPE hS1
    hG hi hν D hρ hKmax hK₀ hK hpos rho hsmooth hcalc hrho
  obtain ⟨c₂, h₂⟩ := hS1 F G T i ν hG hi hν D hρ K hKmax hK₀ hK hpos rho hsmooth hcalc hrho
  obtain ⟨c₃, h₃⟩ := hS2 F G T i ν hG hi hν D hρ K hKmax hK₀ hK hpos rho hsmooth hcalc hrho
  refine ⟨max c₁ (max c₂ c₃),
    fun S μM hμM n e β hβc hβs φ ψ hφ hψ lam lam' Tp hTp => ?_⟩
  have := hμM
  have hT₁ : ∀ α ∈ simpleRelativeRoots i ν, c₁ < eval T α Tp :=
    fun α hα => (le_max_left _ _).trans_lt (hTp α hα)
  have hT₂ : ∀ α ∈ simpleRelativeRoots i ν, c₂ < eval T α Tp :=
    fun α hα => ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hTp α hα)
  have hT₃ : ∀ α ∈ simpleRelativeRoots i ν, c₃ < eval T α Tp :=
    fun α hα => ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hTp α hα)
  have hSQ : S.1 ⊆ simpleFinset ν hG hi := Finset.mem_powerset.mp S.2
  obtain ⟨W, hWo, hW0, hW⟩ := h₂ S μM hμM n e β hβc hβs φ ψ hφ hψ Tp hT₂
  have hv := hasRegularizedLeviTruncatedInnerProduct_parameterTwist_of_convergent hG hi hν D hK₀
    hρ S.1 hSQ (hK S) μM Tp e β (halfModulusParameter F _) (halfModulusParameter F _) lam lam'
    φ ψ (h₁ S μM hμM n e β hβc hβs φ ψ hφ hψ Tp hT₁) hWo hW0 hW
  rwa [h₃ S μM hμM n e β hβc hβs φ ψ hφ hψ Tp hT₃] at hv

end Langlands.Global
