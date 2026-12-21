import Langlands.Endoscopy.CoTempered.ArthurMultipliers

/-! # A common Euler denominator for the Arthur multipliers -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open CommonClosureWeilDeligne
open Langlands.Endoscopy.ClassicalReflection

universe u

namespace ArthurMultipliers

private def twice (D : ReciprocalEntire) : ReciprocalEntire where
  denominator s := D.denominator (2 * s)
  entire := D.entire.comp (show Differentiable ℂ (fun s : ℂ => 2 * s) by fun_prop)
  nonzero := by
    obtain ⟨z,hz⟩ := D.nonzero
    exact ⟨z / 2, by simpa only [mul_div_cancel₀ z two_ne_zero] using hz⟩

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : AdditiveCharacter F (baseExtension F)}
  (μ : SelfDualMeasure F (baseExtension F) ψ)
  (U V : GradedPair.{u,u} F (baseExtension F))

private def euler : ReciprocalEntire :=
  spectralReciprocal (WeilDeligne.kernelOperator U.pair (inertia F (baseExtension F))
    (parameterFrobenius F (baseExtension F)).val) _ (card_gt_one F (baseExtension F))

private def determinant (c : ℂ) : ReciprocalEntire :=
  ((euler U).shift c).mul (twice ((euler V).shift c))

private def eps (c : ℂ) : SpectralEpsilon where
  val s := (Tower.epsilon μ U).val (c + s) * (Tower.epsilon μ V).val (c + 2 * s)
  entire :=
    ((Tower.epsilon μ U).entire.comp (show Differentiable ℂ (fun s => c + s) by fun_prop)).mul
      ((Tower.epsilon μ V).entire.comp (show Differentiable ℂ (fun s => c + 2 * s) by fun_prop))

private theorem modified_eq (s : ℂ) :
    Tower.modified μ U s =
      let t := (U.weight : ℂ) * s
      (Tower.epsilon μ U |>.val t : ℂ) * (euler U).denominator t /
        (euler U).denominator (t + 1) := by
  let t := (U.weight : ℂ) * s
  let D := (euler U).denominator
  let e : ℂ := (Tower.epsilon μ U).val t
  change e * (D (1 + t))⁻¹ / (D t)⁻¹ = e * D t / D (t + 1)
  rw [add_comm 1, div_eq_mul_inv, inv_inv, div_eq_mul_inv, mul_right_comm]

private theorem product_eq (hu : U.weight = 1) (hv : V.weight = 2) (s : ℂ) :
    Tower.modified μ U s * Tower.modified μ V s =
      ((eps μ U V 0).val s : ℂ) * (determinant U V 0).denominator s /
        (determinant U V 1).denominator s := by
  rw [modified_eq, modified_eq]
  simp only [hu, hv, Nat.cast_one, Nat.cast_ofNat, one_mul, determinant, twice,
    ReciprocalEntire.denominator_mul, ReciprocalEntire.denominator_shift, eps,
    Units.val_mul, add_zero, zero_add, div_mul_div_comm]
  rw [mul_mul_mul_comm]

end ArthurMultipliers
open ArthurMultipliers

set_option maxHeartbeats 800000 in
theorem arthurMultipliers : ArthurMultipliersStatement.{u} := by
  intro p hp F E m n d ψ μ X Y T I r a k
  let U := GradedPair.induced F (baseExtension F) E bot_le (mixedPair X Y)
  let V := Tower.second T
  let H := eps μ U V (1 / 2)
  let G := eps μ U V 0
  let B := determinant U V 0
  let C := determinant U V 1
  let D := fun s => (H.val s : ℂ) * C.denominator s
  let Q := fun s => (G.val s : ℂ) * B.denominator s
  have ha (s : ℂ) : a s = Q s / D s := by
    have h : twoGrades μ X Y T s = Q s / C.denominator s := by
      rw [twoGrades, ← Tower.modified_second]
      exact product_eq μ U V rfl rfl s
    change twoGrades μ X Y T s / (H.val s : ℂ) = Q s / ((H.val s : ℂ) * C.denominator s)
    simp only [h, div_eq_mul_inv, mul_inv]
    ac_rfl
  have he (s : ℂ) : r s = k s * a s := by
    change gradedMultiplier μ X Y T I s = arthurLeft μ X Y T I s * arthurSameLevi μ X Y T s
    rw [arthurLeft, arthurSameLevi, mul_assoc, mul_div_cancel₀ _ (Units.ne_zero _)]
    simp only [gradedMultiplier, twoGrades, inv_inv, mul_inv, mul_comm]
  have hk : Differentiable ℂ k :=
    (differentiable_const (weylLambda μ I : ℂ)⁻¹).mul H.entire
  have hk' (s : ℂ) : k s ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Units.ne_zero (weylLambda μ I))) (Units.ne_zero (H.val s))
  have hQ : Differentiable ℂ Q := G.entire.mul B.entire
  have hD : Differentiable ℂ D := H.entire.mul C.entire
  refine ⟨he, fun s _ => hk.analyticAt s, hk', D, k * Q, Q, fun s _ => hD.analyticAt s,
    fun s _ => (hk.mul hQ).analyticAt s, fun s _ => hQ.analyticAt s, ?_, ?_⟩
  · obtain ⟨t,ht⟩ := (B.mul C).nonzero
    rw [ReciprocalEntire.denominator_mul, mul_ne_zero_iff] at ht
    have hn : Q t ≠ 0 := mul_ne_zero (Units.ne_zero (G.val t)) ht.1
    exact ⟨t, mul_ne_zero (Units.ne_zero (H.val t)) ht.2, mul_ne_zero (hk' t) hn, hn⟩
  · intro s
    exact ⟨by rw [he, ha, Pi.mul_apply, ← mul_div_assoc], ha s⟩

end Langlands.Endoscopy.CoTempered.MainDiagram
