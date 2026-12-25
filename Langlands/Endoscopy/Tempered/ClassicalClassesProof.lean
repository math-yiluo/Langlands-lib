import Langlands.Endoscopy.Tempered.ClassicalClassesStatement
import Langlands.Endoscopy.Tempered.ResidualClassesProof
import Langlands.Endoscopy.Tempered.LeviFixedClassesProof
import Langlands.Endoscopy.Tempered.CycleNormalizationProof

/-! # The fixed inducing family and the residual packet

This file proves `Langlands.Endoscopy.Tempered.ClassicalClassesStatement`. The residual
classes come from `residualClasses`, the extensions on the general linear factors from
`cycleNormalization`, and the identification of the fixed classes of the Levi family from
`leviFixedClasses`. The weighted sum over fixed classes is regrouped by `sum_fixed_tags`.
-/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange Whittaker
open Langlands.Endoscopy.Classification Packet
universe u v w i g r o l e m y d h b x j t

/-- Regroup the original packet sum without erasing repeated occurrences: weighting each
class by `z` times its number of occurrences and summing gives `z` times the sum over all
occurrences. -/
theorem sum_fixed_tags {I : Type i} [Fintype I] {K : I → Type t} [∀ b, Fintype (K b)]
    {J : Type j} [Fintype J] [DecidableEq J] (tag : ∀ b, K b → J) (z : ℂ) (F : J → ℂ) :
    (∑ d, (z * ∑ b, ∑ k : K b, if tag b k = d then (1 : ℂ) else 0) * F d) =
      z * ∑ b, ∑ k : K b, F (tag b k) := by
  simp_rw [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp

set_option maxHeartbeats 2800000 in
/-- From the component of the residual packet and the GL cycles to the fixed
classes and the weighted sum in the connected Levi coordinates. -/
theorem classicalClasses :
    ClassicalClassesStatement.{u,v,w,i,g,r,o,l,e,m,y,d,h,b,x} := by
  intro W _ _ K B x hp hpair hmf s ε hcomp
  obtain ⟨hadm, ⟨S⟩, hs⟩ :=
    residualClasses.{u,v,w,i,g,r,o,0} B x hp hpair hmf s ε hcomp
  obtain ⟨q, R, tag, label, hR, htag, heq, hl, hext⟩ := hs S
  refine ⟨hadm, S, q, R, tag, label, hR, htag, heq, hl, ?_⟩
  intro M _ _ w F _ E _ _ _ _ _ σ hσ ι _ _ r n len sign H _ _ _ _ _ _ _ _ μ _ α θ hθ
    β hθᵣ V _ _ ρ hρ hβ N ψ Match hgl Y
  -- The factor automorphism at `r`, read on the residual group through `β`.
  let η := β.symm.toMulEquiv.trans ((θ r).trans β.toMulEquiv)
  have hη : ∀ h : residualGroup B x, (η h : (B.group x).X) = ε * h * ε⁻¹ := by
    intro h
    change (β (θ r (β.symm h)) : (B.group x).X) = _
    rw [hθᵣ, β.apply_symm_apply]
  have hβη : ∀ h, β (θ r h) = η (β h) := by
    intro h
    change β (θ r h) = β (θ r (β.symm (β h)))
    rw [β.symm_apply_apply]
  -- Every factor other than `r` is a GL cycle, hence carries an extension.
  have hcyc (a : Fin q) (i : ι) (hi : i ≠ r) : Nonempty (Extension (θ i) (ρ a i)) := by
    obtain ⟨T, _⟩ := (cycleNormalization σ hσ (n i) (len i) (sign i) (μ i) (θ i) (N i)
      (ψ i) (ρ a i) (hρ a i).1 (Match i) (hgl i hi a)).2
    exact ⟨T⟩
  obtain ⟨hL, hfix⟩ := leviFixedClasses.{h,m,b,0,y,x,g,r} w r α θ hθ R η β.toMulEquiv hR
    (hext η hη) hβη ρ hρ hβ hcyc
  refine ⟨hL, fun L h => ?_⟩
  obtain ⟨hd, e, he⟩ := hfix L h
  refine ⟨hd, e, he, ?_⟩
  intro tag'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨d, rfl⟩ := e.surjective a
    obtain ⟨b, k, rfl⟩ := htag d
    exact ⟨b, k, rfl⟩
  · intro b k
    dsimp only [tag']
    rw [he]
    exact heq b k
  · intro b k z
    simpa only [tag', he] using hl b k z
  · intro z c F
    exact sum_fixed_tags tag' z F

end Langlands.Endoscopy.Tempered
