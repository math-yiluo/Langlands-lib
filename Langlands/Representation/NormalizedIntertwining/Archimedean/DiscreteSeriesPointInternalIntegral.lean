import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalRadical
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalIntegral

/-! # The convergent integral for an internal refinement permutation -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric Langlands.HarmonicAnalysis
  LeviTensor MeasureTheory
open private normalizedDeterminantAbs_weylRepresentative normalizedDeterminantAbs_inversionRadical
  from Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalIntegral

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {R : BlockRefinement B}
  (σ : ∀ i, Equiv.Perm (Fin (R i).length))

/-- The inducing map for the permutation of the fine blocks of one coarse block. -/
abbrev InternalRefinementMap (δ : ∀ i, Blocks F (R i)) (v : ∀ i, Fin (R i).length → ℂ)
    (i : Fin B.length) :=
  InducedMap (δ i) (v i) (permutedBlocks (σ i) (δ i)) (permutedParameter (σ i) (v i))

/-- Extend an inner intertwiner to the scalar functions used in the coarse slices. -/
def extendInternalRefinementMap (δ : ∀ i, Blocks F (R i)) (v : ∀ i, Fin (R i).length → ℂ)
    (A : ∀ i, InternalRefinementMap σ δ v i) (i : Fin B.length) :
    (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] (GeneralLinear (B.size i) F → ℂ) :=
  extendLinear (inducedKFinite (δ i) (v i)) ((inducedKFinite (permutedBlocks (σ i) (δ i))
    (permutedParameter (σ i) (v i))).subtype.comp (A i).val)

private abbrev internalRadicalPoint (i : Fin B.length) (x : InversionCoordinates (R i) (σ i) → F) :
    GeneralLinear (B.size i) F :=
  (weylRepresentative F (R i) (σ i))⁻¹ * inversionRadical F (R i) (σ i) x

private theorem inducingCharacter_internalRadicalPoint (s : Fin B.length → ℂ)
    (x : ∀ i, InversionCoordinates (R i) (σ i) → F) :
    inducingCharacter B s (fun i => internalRadicalPoint σ i (x i)) = 1 := by
  have h (i : Fin B.length) : normalizedDeterminantAbs F (B.size i) (internalRadicalPoint σ i (x i)) = 1 := by
    simp only [internalRadicalPoint, map_mul, map_inv, normalizedDeterminantAbs_weylRepresentative,
      normalizedDeterminantAbs_inversionRadical, inv_one, mul_one]
  unfold inducingCharacter
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [h, Units.val_one, NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow]

variable [MeasurableSpace F] (μ : AdditiveHaarMeasure F) [SigmaFinite μ.measure]

private theorem internalRefinement_tensorIntegral (δ : ∀ i, Blocks F (R i))
    (v : ∀ i, Fin (R i).length → ℂ) (A : ∀ i, InternalRefinementMap σ δ v i)
    (hA : ∀ i, IsIntertwiningIntegral μ (σ i) (δ i) (v i) (A i))
    (p : B.Levi F) {φ : B.Levi F → ℂ}
    (hφ : φ ∈ leviSpan (fun i => inducedKFinite (δ i) (v i))) :
    let μi := fun i => Measure.pi fun _ : InversionCoordinates (R i) (σ i) => μ.measure
    let g : (∀ i, InversionCoordinates (R i) (σ i) → F) → ℂ :=
      fun x => φ (fun i => internalRadicalPoint σ i (x i) * p i)
    Integrable g (Measure.pi μi) ∧
      ∫ x, g x ∂Measure.pi μi = tensorOp (extendInternalRefinementMap σ δ v A) φ p := by
  let μi := fun i => Measure.pi fun _ : InversionCoordinates (R i) (σ i) => μ.measure
  let L := extendInternalRefinementMap σ δ v A
  let e (x : ∀ i, InversionCoordinates (R i) (σ i) → F) : B.Levi F :=
    fun i => internalRadicalPoint σ i (x i) * p i
  change Integrable (φ ∘ e) (Measure.pi μi) ∧ ∫ x, φ (e x) ∂Measure.pi μi = tensorOp L φ p
  refine leviSpan_induction (p := fun φ => Integrable (φ ∘ e) (Measure.pi μi) ∧
    ∫ x, φ (e x) ∂Measure.pi μi = tensorOp L φ p) (fun u hu => ?_) ?_ ?_ ?_ hφ
  · let f (i : Fin B.length) (x : InversionCoordinates (R i) (σ i) → F) :=
      u i (internalRadicalPoint σ i x * p i)
    have hf (i : Fin B.length) : Integrable (f i) (μi i) := (hA i ⟨u i, hu i⟩ (p i)).1
    have he (i : Fin B.length) : ∫ x, f i x ∂μi i = L i (u i) (p i) := by
      change ∫ x, f i x ∂μi i = extendLinear (inducedKFinite (δ i) (v i))
        ((inducedKFinite (permutedBlocks (σ i) (δ i))
          (permutedParameter (σ i) (v i))).subtype.comp (A i).val) (u i) (p i)
      rw [extendLinear_apply_of_mem _ _ (hu i)]
      exact (hA i ⟨u i, hu i⟩ (p i)).2
    refine ⟨Integrable.fintype_prod_dep hf, ?_⟩
    rw [tensorOp_prodFun]
    change ∫ x, (∏ i, f i (x i)) ∂Measure.pi μi = ∏ i, L i (u i) (p i)
    rw [integral_fintype_prod_eq_prod f]
    exact Finset.prod_congr rfl fun i _ => he i
  · simp only [Function.comp_def, Pi.zero_apply, map_zero, integral_zero]
    exact ⟨integrable_zero _ _ _, trivial⟩
  · intro φ ψ hφ hψ
    refine ⟨hφ.1.add hψ.1, ?_⟩
    change ∫ x, (φ (e x) + ψ (e x)) ∂Measure.pi μi = _
    calc
      _ = (∫ x, φ (e x) ∂Measure.pi μi) + ∫ x, ψ (e x) ∂Measure.pi μi := integral_add hφ.1 hψ.1
      _ = _ := by rw [hφ.2, hψ.2, map_add, Pi.add_apply]
  · intro a φ hφ
    refine ⟨hφ.1.const_mul a, ?_⟩
    change ∫ x, (a * φ (e x)) ∂Measure.pi μi = _
    rw [integral_const_mul, hφ.2, map_smul, Pi.smul_apply, smul_eq_mul]

/-- The integrand of the fine internal permutation, evaluated at an ambient group element. -/
def internalRefinementIntegrand (f : GeneralLinear N F → ℂ) (g : GeneralLinear N F)
    (x : InversionCoordinates (B.flatten R) (internalRefinementPermutation B R σ) → F) : ℂ :=
  f ((weylRepresentative F (B.flatten R) (internalRefinementPermutation B R σ))⁻¹ *
    inversionRadical F (B.flatten R) (internalRefinementPermutation B R σ) x * g)

/-- Integrating the fine internal-permutation kernel. -/
def internalRefinementIntegral (f : GeneralLinear N F → ℂ) (g : GeneralLinear N F) : ℂ :=
  ∫ x, internalRefinementIntegrand σ f g x ∂Measure.pi fun _ => μ.measure

/-- Where the inner integrals converge, the fine slice operator is their tensor product. -/
def InternalRefinementSliceIntegralStatement : Prop :=
  ∀ (F : Type) [RCLike F] [MeasurableSpace F] (μ : AdditiveHaarMeasure F) [SigmaFinite μ.measure]
    (N : ℕ) (B : BlockShape N) (R : BlockRefinement B)
    (σ : ∀ i, Equiv.Perm (Fin (R i).length)) (δ : ∀ i, Blocks F (R i))
    (v : ∀ i, Fin (R i).length → ℂ) (s : Fin B.length → ℂ)
    (A : ∀ i, InternalRefinementMap σ δ v i),
    (∀ i, IsIntertwiningIntegral μ (σ i) (δ i) (v i) (A i)) →
    ∀ (f : GeneralLinear N F → ℂ) (g : GeneralLinear N F),
      slice B s f g ∈ leviSpan (fun i => inducedKFinite (δ i) (v i)) →
      (∀ p : B.Levi F, Integrable (internalRefinementIntegrand σ f (B.leviEmbedding F p * g))
        (Measure.pi fun _ => μ.measure)) ∧
      slice B s (internalRefinementIntegral σ μ f) g =
        tensorOp (extendInternalRefinementMap σ δ v A) (slice B s f g)

set_option maxHeartbeats 2400000 in
theorem internalRefinementSliceIntegral : InternalRefinementSliceIntegralStatement := by
  intro F _ _ μ _ N B R σ δ v s A hA f g hf
  let u := internalRefinementPermutation B R σ
  let e := internalInversionCoordinateFunctions B R σ F
  let μ₀ := Measure.pi fun _ : InversionCoordinates (B.flatten R) u => μ.measure
  let μ₁ := Measure.pi fun i : Fin B.length => Measure.pi fun _ : InversionCoordinates (R i) (σ i) => μ.measure
  have h (p : B.Levi F) :
      Integrable (internalRefinementIntegrand σ f (B.leviEmbedding F p * g)) μ₀ ∧
      slice B s (internalRefinementIntegral σ μ f) g p =
        tensorOp (extendInternalRefinementMap σ δ v A) (slice B s f g) p := by
    let X := internalRefinementIntegrand σ f (B.leviEmbedding F p * g)
    have hF (y : ∀ i, InversionCoordinates (R i) (σ i) → F) :
        (inducingCharacter B s p)⁻¹ * X (e.symm y) =
          slice B s f g (fun i => internalRadicalPoint σ i (y i) * p i) := by
      let b : B.Levi F := fun i => internalRadicalPoint σ i (y i)
      have hx (i : Fin B.length) : (fun q => e.symm y (internalInversionCoordinatesEquiv B R σ ⟨i, q⟩)) = y i :=
        funext fun q => internalInversionCoordinateFunctions_symm_apply B R σ F y i q
      have hm : (weylRepresentative F (B.flatten R) u)⁻¹ * inversionRadical F (B.flatten R) u (e.symm y) =
          B.leviEmbedding F b := by
        dsimp only [u]
        rw [weylRepresentative_internalRefinementPermutation, inversionRadical_internalRefinementPermutation]
        simp only [hx, ← map_inv, ← map_mul]
        rfl
      have hχ : inducingCharacter B s (b * p) = inducingCharacter B s p := by
        rw [inducingCharacter_mul, inducingCharacter_internalRadicalPoint σ s y, one_mul]
      change (inducingCharacter B s p)⁻¹ *
        f ((weylRepresentative F (B.flatten R) u)⁻¹ * inversionRadical F (B.flatten R) u (e.symm y) *
          (B.leviEmbedding F p * g)) = slice B s f g (b * p)
      rw [hm, ← mul_assoc, ← map_mul, slice]
      exact congrArg (fun c : ℂ => c⁻¹ * f (B.leviEmbedding F (b * p) * g)) hχ.symm
    obtain ⟨hI, hEval⟩ := internalRefinement_tensorIntegral σ μ δ v A hA p hf
    have hPres : MeasurePreserving e.symm μ₁ μ₀ :=
      (measurePreserving_internalInversionCoordinateFunctions B R σ F μ.measure).symm
    refine ⟨?_, ?_⟩
    · have h : Integrable (fun y => (inducingCharacter B s p)⁻¹ * X (e.symm y)) μ₁ :=
        hI.congr (Filter.Eventually.of_forall fun y => (hF y).symm)
      have hScaled := h.const_mul (inducingCharacter B s p)
      apply (hPres.integrable_comp_emb e.symm.measurableEmbedding).mp
      change Integrable (fun y => X (e.symm y)) μ₁
      simpa only [← mul_assoc, mul_inv_cancel₀ (inducingCharacter_ne_zero s p), one_mul] using hScaled
    · change (inducingCharacter B s p)⁻¹ * (∫ x, X x ∂μ₀) = _
      rw [← hPres.integral_comp' X, ← integral_const_mul]
      change (∫ y, (inducingCharacter B s p)⁻¹ * X (e.symm y) ∂μ₁) = _
      exact (integral_congr_ae (Filter.Eventually.of_forall hF)).trans hEval
  exact ⟨fun p => (h p).1, funext fun p => (h p).2⟩

end Langlands.NormalizedIntertwining.Archimedean
