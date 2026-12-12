import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics
import Langlands.Representation.NormalizedIntertwining.Archimedean.CharacterBlockInduction

/-! # Entire numerator for an unsigned Weyl representative -/

noncomputable section

open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] [MeasurableSpace F]
  {n : ℕ} {π : Blocks F (singletons n)}

set_option maxHeartbeats 1000000 in
/-- In singleton induction, the diagonal sign in the Tits representative
acts through the inducing character. Removing it gives an entire numerator
for the integral in matrix-entry coordinates at the unsigned representative. -/
theorem MeromorphicFamily.exists_entire_unsignedIntertwiningIntegral
    (μ : AdditiveHaarMeasure F) (w : Equiv.Perm (Fin (singletons n).length))
    (P : MeromorphicFamily π (permutedBlocks w π) id (permutedParameter (B := singletons n) w))
    (χ : Fin n → GeneralLinear 1 F →* ℂˣ)
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
    (f : inducedKFinite π 0) (g : GeneralLinear n F) :
    ∃ H : (Fin n → ℂ) → ℂ, Differentiable ℂ H ∧
      ∀ s : Fin n → ℂ, P.IsRegularAt s →
        IsIntertwiningIntegral (B := singletons n) μ w π s (P.value s) →
        let J := fun x : InversionRoot w → F => (changeExponents (singletons n) π 0 s f).val
          ((permutation n F w)⁻¹ * ((inversionCoordinates w).symm x).val * g)
        Integrable J (Measure.pi fun _ => μ.measure) ∧
          H s = P.den s * ∫ x, J x ∂(Measure.pi fun _ => μ.measure) := by
  let B := singletons n
  let τ := B.blockPermutation w⁻¹
  have hτ : τ = w := by simp [τ, B, singletons_blockPermutation]
  let a : Fin n → Fˣ := fun i => (-1 : Fˣ) ^ titsExponent τ i
  let m := singletonLevi F a
  have hm : B.leviEmbedding F m = titsSign F τ := by
    rw [leviEmbedding_singletonLevi]
    apply Units.ext
    simp [Iwasawa.diagonalUnits_val, titsSign, a, Units.val_pow_eq_pow_val]
  have hsign : (titsSign F τ)⁻¹ = titsSign F τ := Units.ext rfl
  let C (s : Fin n → ℂ) := characterInducingMultiplier χ s m
  have hC : Differentiable ℂ C := by
    unfold C characterInducingMultiplier inducingCharacter
    apply Differentiable.mul_const
    let b (i : Fin n) (s : Fin n → ℂ) :=
      (↑↑↑(normalizedDeterminantAbs F 1 (m i)) : ℂ) ^
        (s i + (blockHalfExponent (singletons n).size i : ℂ))
    have hb (i : Fin n) : Differentiable ℂ (b i) := by
      exact ((differentiable_apply i).add_const _).const_cpow (.inl (by
        exact_mod_cast Units.ne_zero (normalizedDeterminantAbs F 1 (m i))))
    intro s
    exact (HasFDerivAt.finsetProd (u := Finset.univ) (g' := fun i => fderiv ℂ (b i) s)
      fun i _ => (hb i s).hasFDerivAt).differentiableAt
  have hCn (s : Fin n → ℂ) : C s ≠ 0 :=
    mul_ne_zero (inducingCharacter_ne_zero s m)
      (Finset.prod_ne_zero_iff.mpr fun i _ => (χ i (m i)).ne_zero)
  let N (s : Fin n → ℂ) := ((P.num s).val (changeExponents B π 0 s f)).val g
  have hN : Differentiable ℂ N := P.differentiable_num_eval_changeExponents
    (differentiable_pi.mpr fun i => differentiable_apply (w⁻¹ i)) 0 f g
  have hH : Differentiable ℂ (fun s => N s / C s) := by
    simp only [div_eq_mul_inv]
    change Differentiable ℂ (N * C⁻¹)
    exact hN.mul (hC.inv hCn)
  refine ⟨fun s => N s / C s, hH, ?_⟩
  intro s hs hI
  have hUnsigned (ρ : Equiv.Perm (Fin n)) (hρ : τ = ρ) :
      let J := fun x : InversionRoot ρ → F => (changeExponents B π 0 s f).val
        ((permutation n F ρ)⁻¹ * ((inversionCoordinates ρ).symm x).val * g)
      Integrable J (Measure.pi fun _ => μ.measure) ∧
        N s / C s = P.den s * ∫ x, J x ∂(Measure.pi fun _ => μ.measure) := by
    subst ρ
    let fₛ := changeExponents B π 0 s f
    let e := Unnormalized.inversionCoordinatesEquiv B w
    let A := MeasurableEquiv.piCongrLeft (fun _ : InversionRoot τ => F) e
    have hA : MeasurePreserving A
        (Measure.pi fun _ : InversionCoordinates B w => μ.measure)
        (Measure.pi fun _ : InversionRoot τ => μ.measure) :=
      measurePreserving_piCongrLeft (fun _ : InversionRoot τ => μ.measure) e
    let J (x : InversionRoot τ → F) :=
      fₛ.val ((permutation n F τ)⁻¹ * ((inversionCoordinates τ).symm x).val * g)
    let K (x : InversionCoordinates B w → F) :=
      fₛ.val ((weylRepresentative F B w)⁻¹ * inversionRadical F B w x * g)
    have hK (x : InversionRoot τ → F) : K (A.symm x) = C s * J x := by
      change fₛ.val ((weylRepresentative F B w)⁻¹ *
        inversionRadical F B w (fun c => x (Unnormalized.inversionCoordinatesEquiv B w c)) * g) = _
      rw [inversionRadical_eq_inversionCoordinates_symm B w F x, weylRepresentative, titsLift,
        mul_inv_rev, hsign, ← hm, mul_assoc, mul_assoc,
        inducedKFinite_character_covariance χ hχ]
      simp only [C, J, mul_assoc]
      rfl
    have hIK : Integrable K (Measure.pi fun _ => μ.measure) := (hI fₛ g).1
    have hScaled :
        Integrable (fun x => C s * J x) (Measure.pi fun _ : InversionRoot τ => μ.measure) := by
      simpa only [Function.comp_def, hK] using
        (hA.symm.integrable_comp_emb A.symm.measurableEmbedding).mpr hIK
    refine ⟨?_, ?_⟩
    · convert hScaled.const_mul (C s)⁻¹ using 1
      funext x
      rw [← mul_assoc, inv_mul_cancel₀ (hCn s), one_mul]
    · have hInt : (∫ x, K x ∂(Measure.pi fun _ => μ.measure)) =
          C s * ∫ x, J x ∂(Measure.pi fun _ => μ.measure) := by
        rw [← hA.symm.integral_comp' K]
        simp only [hK, integral_const_mul]
      have hValue := (hI fₛ g).2
      change (∫ x, K x ∂(Measure.pi fun _ => μ.measure)) = (P.den s)⁻¹ * N s at hValue
      rw [hInt] at hValue
      apply (div_eq_iff (hCn s)).mpr
      calc
        N s = P.den s * ((P.den s)⁻¹ * N s) := by
          rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
        _ = P.den s * (C s * ∫ x, J x ∂(Measure.pi fun _ => μ.measure)) := by rw [← hValue]
        _ = _ := by ring
  exact hUnsigned w hτ

end Langlands.NormalizedIntertwining.Archimedean
