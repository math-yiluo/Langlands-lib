import Langlands.Global.GeneralLinearResidualBlockSwapEulerProduct
import Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingReduction

/-! # Partial Rankin–Selberg normalization of block-swap evaluations -/

noncomputable section

open NumberField

set_option autoImplicit false

universe u uQ

namespace Langlands.Global.GeneralLinearResidual

open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open CuspidalPairBoundaryNonvanishing (IsPartialPairLFunction)
open FunctionalEquationComparison (MeromorphicEq eq_on_halfplane_meromorphicEq)
open RankinSelbergGlobal (partialEulerProduct)

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r t : ℕ} {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {D : CuspidalSpectralPresentation.{u, uQ} T} {D' : CuspidalSpectralPresentation.{u, uQ} T'}
  {S : Finset (FinitePlace F)} {hD : D.exceptional ⊆ S} {hD' : D'.exceptional ⊆ S}

/-- A partial pair \(L\)-function gives the unramified block-swap scalar, with both
its values in the ratio nonzero, sufficiently far to the right. -/
theorem exists_partialBlockSwapScalar_eq_div {L : ℂ → ℂ}
    (hL : IsPartialPairLFunction D D' hD hD' L) :
    ∃ σ : ℝ, ∀ z : ℂ, σ < z.re →
      partialBlockSwapScalar D D' hD hD' z = L z / L (z + 1) ∧
      L z ≠ 0 ∧ L (z + 1) ≠ 0 := by
  obtain ⟨σ, hσ⟩ := hL.2
  obtain ⟨τ, hτ⟩ := exists_partialEulerProduct_ne_zero D D' hD hD'
  have hvalue (z : ℂ) (hz : σ < z.re) : partialEulerProduct D D' hD hD' z = L z :=
    (hσ z hz).2.tprod_eq
  refine ⟨max σ τ, fun z hz => ?_⟩
  have hshift : z.re < (z + 1).re := by simp
  have hzσ : σ < z.re := (le_max_left σ τ).trans_lt hz
  have hzτ : τ < z.re := (le_max_right σ τ).trans_lt hz
  refine ⟨?_, ?_, ?_⟩
  · rw [partialBlockSwapScalar, hvalue z hzσ, hvalue (z + 1) (hzσ.trans hshift)]
  · simpa only [hvalue z hzσ] using hτ z hzτ
  · simpa only [hvalue (z + 1) (hzσ.trans hshift)] using hτ (z + 1) (hzτ.trans hshift)

/-- The pointwise quotient of a scalar block-swap evaluation by the partial
Rankin–Selberg ratio at the places outside the exceptional set. -/
def partialNormalizedBlockSwapValue (L M : ℂ → ℂ) (z : ℂ) : ℂ :=
  M z / (L z / L (z + 1))

theorem meromorphic_partialNormalizedBlockSwapValue {L M : ℂ → ℂ}
    (hL : Meromorphic L) (hM : Meromorphic M) :
    Meromorphic (partialNormalizedBlockSwapValue L M) :=
  hM.fun_div (hL.fun_div (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hL))

/-- Removing the partial ratio from a factored block-swap evaluation recovers the
remaining factor throughout a right half-plane. -/
theorem exists_partialNormalizedBlockSwapValue_eq {L M R : ℂ → ℂ}
    (hL : IsPartialPairLFunction D D' hD hD' L) {σ : ℝ}
    (hM : ∀ z : ℂ, σ < z.re → M z = partialBlockSwapScalar D D' hD hD' z * R z) :
    ∃ τ : ℝ, ∀ z : ℂ, τ < z.re → partialNormalizedBlockSwapValue L M z = R z := by
  obtain ⟨τ, hτ⟩ := exists_partialBlockSwapScalar_eq_div hL
  refine ⟨max σ τ, fun z hz => ?_⟩
  obtain ⟨hscalar, hL₀, hL₁⟩ := hτ z ((le_max_right σ τ).trans_lt hz)
  rw [partialNormalizedBlockSwapValue, hM z ((le_max_left σ τ).trans_lt hz), hscalar,
    mul_comm, mul_div_cancel_right₀ _ (div_ne_zero hL₀ hL₁)]

/-- The partial normalization of a meromorphic block-swap evaluation agrees as a
meromorphic germ with any continuation of the remaining factor. -/
theorem partialNormalizedBlockSwapValue_meromorphicEq {L M R : ℂ → ℂ}
    (hL : IsPartialPairLFunction D D' hD hD' L) (hMm : Meromorphic M) (hRm : Meromorphic R)
    {σ : ℝ}
    (hM : ∀ z : ℂ, σ < z.re → M z = partialBlockSwapScalar D D' hD hD' z * R z) :
    MeromorphicEq (partialNormalizedBlockSwapValue L M) R := by
  obtain ⟨τ, hτ⟩ := exists_partialNormalizedBlockSwapValue_eq hL hM
  exact eq_on_halfplane_meromorphicEq
    (meromorphic_partialNormalizedBlockSwapValue (meromorphicOn_univ.mp hL.1) hMm) hRm hτ

end Langlands.Global.GeneralLinearResidual
