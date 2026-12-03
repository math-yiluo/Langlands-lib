import Langlands.Global.AdelicRelativeTruncatedLinearPairingPolyExpStatement
import Langlands.Global.AdelicRelativeTruncationProjectionPairingStatement

/-! # Lapid's formula (11) for Levi subgroups from its linear half and the projection property

Lapid 2011, (11) (p.321), for the Levi subgroup `M_Q`, follows from two statements:

* `RelativeTruncationProjectionPairingStatement`: for sufficiently regular `T`,
  `∫ Λ^{T,Q} φ · conj(Λ^{T,Q} ψ) = ∫ Λ^{T,Q} φ · conj(ψ)` on `M_Q(F) \ M_Q(𝔸)¹`;
* `RelativeTruncatedLinearPairingPolyExpStatement`: the right-hand side is a polynomial
  exponential function of `T` on a translated chamber, with the exponents and degree budget of
  `RelativeTruncatedInnerProductPolyExpStatement`.

* `relativeTruncatedInnerProductPolyExp_of_linearPairing`: the implication. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- Lapid's formula (11) for the Levi subgroups `M_Q` (`RelativeTruncatedInnerProductPolyExpStatement`)
follows from the projection property of the relative truncation
(`RelativeTruncationProjectionPairingStatement`) and the polynomial-exponential behaviour of the
pairing of a truncated form with an untruncated one
(`RelativeTruncatedLinearPairingPolyExpStatement`). The threshold is the larger of the two
thresholds; the polynomial exponential function is the one of the linear pairing. -/
theorem relativeTruncatedInnerProductPolyExp_of_linearPairing
    (hproj : RelativeTruncationProjectionPairingStatement)
    (hlin : RelativeTruncatedLinearPairingPolyExpStatement) :
    RelativeTruncatedInnerProductPolyExpStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν
  dsimp only
  intro D hρ K hK hK₀ hKS hpos N d rho hsmooth hrho
  obtain ⟨c₁, hc₁⟩ := hproj F G T i ν hG hi hν D hρ K hK hK₀ hKS hpos rho hsmooth hrho
  obtain ⟨c₂, hc₂⟩ := hlin F G T i ν hG hi hν D hρ K hK hK₀ hKS hpos rho hsmooth hrho
  refine ⟨max c₁ c₂, fun b n => ?_⟩
  obtain ⟨l, hl⟩ := hc₂ b n
  refine ⟨l, ?_⟩
  intro SQ hSQ μM hμM φ ψ hφ hψ k k' hk hk' lam lam' f f' hf hf' hφc hψc g
  obtain ⟨P, hP, hPT⟩ :=
    hl SQ hSQ μM hμM φ ψ hφ hψ k k' hk hk' lam lam' f f' hf hf' hφc hψc g
  refine ⟨P, hP, fun Tp hTp => ?_⟩
  have h₁ : ∀ α ∈ simpleRelativeRoots i ν, c₁ < eval T α Tp :=
    fun α hα => lt_of_le_of_lt (le_max_left _ _) (hTp α hα)
  have h₂ : ∀ α ∈ simpleRelativeRoots i ν, c₂ < eval T α Tp :=
    fun α hα => lt_of_le_of_lt (le_max_right _ _) (hTp α hα)
  have e₁ := (hc₁ SQ hSQ μM hμM φ ψ hφ hψ g Tp h₁).2.2
  have e₂ := (hPT Tp h₂).2
  beta_reduce at e₁
  rw [e₁]
  exact e₂

end Langlands.Global
