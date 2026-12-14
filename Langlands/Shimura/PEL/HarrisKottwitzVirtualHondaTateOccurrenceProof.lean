import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateOccurrence
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateMatrixProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateRootTwistProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateSpectrumProof
import Langlands.AbelianVariety.FiniteField.FrobeniusWeilProof

/-! # Detecting the prescribed algebraic number on a finite-field power -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry Langlands.AbelianScheme Polynomial Langlands.PrimeLocalIntegers
open Langlands.AbelianVariety.FrobeniusWeil

namespace Langlands.Shimura.PEL.KottwitzPointCount

theorem virtualFiniteOccurrence (p r s : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [Finite k] (z π t : ℂ) :
    VirtualFiniteOccurrenceStatement p r s k z π t := by
  intro hHT hk hs hz hpow hπ ht
  obtain ⟨α, β, _, _, hmul, hα, m, T, x, hx, he⟩ :=
    virtualRootTwist p r s z π t hs hz hpow hπ ht
  obtain ⟨A, hG, hA, _, hmin⟩ := hHT k α (hk.symm ▸ hα)
  let B := AbelianVariety.toAbelianScheme A
  let b := endToEnd0 B (fieldFrobenius B)
  have hb : minpoly ℚ b = minpoly ℚ α := by
    rw [← hmin, ← minpoly.algHom_eq (end0ToAbelianScheme A) (end0ToAbelianScheme_injective A),
      end0ToAbelianScheme_frobenius0]
    rfl
  obtain ⟨P, u, e, hu⟩ := virtualMatrixTwist p B m T
  refine ⟨P, u, ?_⟩
  intro f hf
  rw [hmul]
  apply virtualTwistSpectrum (End0 B) b m (T.val.map (toRat p)) α β
    (by rw [hb, minpoly.aeval]) ⟨x, hx, he⟩ f
  have h := congrArg e.toAlgHom hf
  rw [map_zero, ← aeval_algHom_apply] at h
  change aeval (e _) f = 0 at h
  rw [hu] at h
  exact h

end Langlands.Shimura.PEL.KottwitzPointCount
