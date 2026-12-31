import Langlands.Stabilization.Descent.DescentTransfer
import Langlands.Stabilization.Descent.DescentFactorsProof
import Langlands.Stabilization.Descent.DescentRowsProof
import Langlands.Stabilization.Descent.DescentProjectionProof
import Mathlib.RingTheory.IntegralDomain

/-! # Proof of the weighted transfer comparison and finite character cancellation -/

namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer

universe u v w

private theorem scalar_identity (h s i₀ g₀ i g : ℂˣ) :
    (h : ℂ) * ((↑(s * h⁻¹ * i₀⁻¹ * g₀⁻¹) : ℂ) * (↑i⁻¹ : ℂ) * (↑g⁻¹ : ℂ)) =
      (↑(i * i₀ * (g * g₀))⁻¹ : ℂ) * (s : ℂ) := by
  simp only [← Units.val_mul]
  congr 1
  simp only [mul_inv_rev]
  calc
    _ = h * h⁻¹ * (g₀⁻¹ * g⁻¹ * (i₀⁻¹ * i⁻¹) * s) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel, one_mul]

private theorem term_eq {W : Type u} {B : Tests.{v,w}} {Y base : DescentTerm B}
    (C : Y.Comparison W base) (hd : base.M.Determines) :
    Y.value = (↑(C.i * C.outside.i * (C.g * C.outside.g))⁻¹ : ℂ) • base.value := by
  have hout := (descentFactors W C.outside).2.2
  have hrow := (descentRows Y.A base.A B Y.M base.M C.rows Y.T base.T
    Y.matching base.matching hd Y.f base.f C.outside.change C.i C.g C.laws).2.2
  unfold DescentTerm.value
  rw [hrow, hout, C.weight, C.baseWeight, smul_smul, smul_smul, scalar_identity]

private theorem character_sum {U : Type u} [CommGroup U] [Fintype U]
    (χ : U →* ℂˣ) (hne : χ ≠ 1) : ∑ t, (↑(χ t)⁻¹ : ℂ) = 0 := by
  refine sum_hom_units_eq_zero ((Units.coeHom ℂ).comp χ⁻¹) fun h => hne ?_
  refine MonoidHom.ext fun t => ?_
  change χ t = 1
  exact inv_eq_one.mp (Units.ext (DFunLike.congr_fun h t))

/-- The weighted comparison (5) and the vanishing lemma of MW VII.7.8. -/
theorem descentTransfer : DescentTransferStatement.{u,v,w} := by
  intro D U _ _ _ e Q₁ Q₂ Q₃ _ _ _ _ _ _ _ _ _ R qInf ω₁ ω₂ compat W B Y base C r hd hr h₁ h₂
  obtain ⟨η, hη, hu⟩ := (descentProjection _ _ _ R _ ω₁ ω₂ 1).1.mp compat
  have hc (x : Q₁ × Q₂ × Q₃) : DescentDiagram.combine ω₁ ω₂ 1 x = ω₁ x.1 * ω₂ x.2.1 :=
    mul_one _
  have heval (x) : η (R.project x) = ω₁ x.1 * ω₂ x.2.1 := (hη x).trans (hc x)
  have h₅ (d) : (Y d).value = (↑(η (qInf (e d)))⁻¹ : ℂ) • base.value := by
    rw [hr, heval, h₁, h₂]
    exact term_eq (C d) hd
  have hsum : (∑ d, (Y d).value) = (∑ t, (↑(η (qInf t))⁻¹ : ℂ)) • base.value := by
    rw [Finset.sum_smul]
    exact Fintype.sum_equiv e _ _ h₅
  refine ⟨η, ⟨heval, h₅, hsum, ?_⟩, ?_⟩
  · intro hne
    have hz : ∑ t, (↑(η (qInf t))⁻¹ : ℂ) = 0 := character_sum (η.toMonoidHom.comp qInf) hne
    rw [hsum, hz, zero_smul]
  · intro ψ hψ
    apply hu
    intro x
    exact (hψ.1 x).trans (hc x).symm

end Langlands.Stabilization.Descent
