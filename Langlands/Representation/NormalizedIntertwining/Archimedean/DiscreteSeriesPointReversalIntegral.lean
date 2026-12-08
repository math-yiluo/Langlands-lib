import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalFactors
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalMatrices
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv

/-!
# The convergent reversal integral on coarse slices

When the intertwining integrals converge, the simultaneous segment reversal
acts on a coarse compact slice by the tensor of the inner reversal operators.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis LeviTensor MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {m : ℕ} (n k : Fin m → ℕ)

local notation "B₀" => segmentShape n k
local notation "C₀" => segmentBlockShape n k
local notation "S₀" => segmentRefinement n k
local notation "w" => segmentReversal k

/-- The constant family of inducing blocks inside one segment. -/
abbrev segmentInnerData (π : ∀ i, Block F (n i + 1)) (i : Fin m) : Blocks F (S₀ i) := fun _ => π i

/-- The type of a map for one of the inner reversals. -/
abbrev SegmentInnerReversalMap (π : ∀ i, Block F (n i + 1)) (v : ∀ i, Fin (k i + 1) → ℂ)
    (i : Fin m) :=
  InducedMap (segmentInnerData n k π i) (v i)
    (permutedBlocks Fin.revPerm (segmentInnerData n k π i)) (permutedParameter Fin.revPerm (v i))

/-- Extend an inner reversal map to a linear map of all scalar functions. -/
def extendSegmentInnerReversal (π : ∀ i, Block F (n i + 1)) (v : ∀ i, Fin (k i + 1) → ℂ)
    (A : ∀ i, SegmentInnerReversalMap n k π v i) (i : Fin m) :
    (GeneralLinear ((C₀).size i) F → ℂ) →ₗ[ℂ] (GeneralLinear ((C₀).size i) F → ℂ) :=
  extendLinear (inducedKFinite (segmentInnerData n k π i) (v i))
    ((inducedKFinite (permutedBlocks Fin.revPerm (segmentInnerData n k π i))
      (permutedParameter Fin.revPerm (v i))).subtype.comp (A i).val)

private theorem normalizedDeterminantAbs_weylRepresentative {N : ℕ} (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) :
    normalizedDeterminantAbs F N (weylRepresentative F B σ) = 1 := by
  apply Units.ext
  apply NNReal.eq
  rw [normalizedDeterminantAbs_apply]
  change ‖(weylRepresentative F B σ).val.det‖ ^ Module.finrank ℝ F = 1
  rw [weylRepresentative, titsLift, Units.val_mul, Matrix.det_mul, norm_mul,
    permutation_coe, Matrix.det_permutation]
  have hs (τ : Equiv.Perm (Fin N)) : ‖((↑(Equiv.Perm.sign τ) : ℤ) : F)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  rw [hs, one_mul]
  change ‖(Matrix.diagonal (fun j => (-1 : F) ^ titsExponent (B.blockPermutation σ⁻¹) j)).det‖ ^
    Module.finrank ℝ F = 1
  rw [Matrix.det_diagonal, norm_prod]
  simp

private theorem normalizedDeterminantAbs_inversionRadical {N : ℕ} (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) (x : InversionCoordinates B σ → F) :
    normalizedDeterminantAbs F N (inversionRadical F B σ x) = 1 := by
  apply Units.ext
  apply NNReal.eq
  rw [normalizedDeterminantAbs_apply, inversionRadical, (permutedShape B σ).det_radicalMatrix]
  simp

private abbrev innerRadicalPoint (i : Fin m) (x : InversionCoordinates (S₀ i) Fin.revPerm → F) :
    GeneralLinear ((C₀).size i) F :=
  (weylRepresentative F (S₀ i) Fin.revPerm)⁻¹ * inversionRadical F (S₀ i) Fin.revPerm x

private theorem inducingCharacter_innerRadicalPoint (s : Fin m → ℂ)
    (x : ∀ i, InversionCoordinates (S₀ i) Fin.revPerm → F) :
    inducingCharacter C₀ s (fun i => innerRadicalPoint n k i (x i)) = 1 := by
  have h (i : Fin m) : normalizedDeterminantAbs F ((C₀).size i) (innerRadicalPoint n k i (x i)) = 1 := by
    simp only [innerRadicalPoint, map_mul, map_inv, normalizedDeterminantAbs_weylRepresentative,
      normalizedDeterminantAbs_inversionRadical, inv_one, mul_one]
  unfold inducingCharacter
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [h, Units.val_one, NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow]

variable [MeasurableSpace F] (μ : AdditiveHaarMeasure F) [SigmaFinite μ.measure]

private theorem innerReversal_tensorIntegral (π : ∀ i, Block F (n i + 1))
    (v : ∀ i, Fin (k i + 1) → ℂ) (A : ∀ i, SegmentInnerReversalMap n k π v i)
    (hA : ∀ i, IsIntertwiningIntegral μ Fin.revPerm (segmentInnerData n k π i) (v i) (A i))
    (p : (C₀).Levi F) {φ : (C₀).Levi F → ℂ}
    (hφ : φ ∈ leviSpan (fun i => inducedKFinite (segmentInnerData n k π i) (v i))) :
    let μi := fun i => Measure.pi fun _ : InversionCoordinates (S₀ i) Fin.revPerm => μ.measure
    let g : (∀ i, InversionCoordinates (S₀ i) Fin.revPerm → F) → ℂ :=
      fun x => φ (fun i => innerRadicalPoint n k i (x i) * p i)
    Integrable g (Measure.pi μi) ∧
      ∫ x, g x ∂Measure.pi μi = tensorOp (extendSegmentInnerReversal n k π v A) φ p := by
  let μi := fun i => Measure.pi fun _ : InversionCoordinates (S₀ i) Fin.revPerm => μ.measure
  let L (i : Fin (C₀).length) := extendSegmentInnerReversal n k π v A i
  let e (x : ∀ i, InversionCoordinates (S₀ i) Fin.revPerm → F) : (C₀).Levi F :=
    fun i => innerRadicalPoint n k i (x i) * p i
  change Integrable (φ ∘ e) (Measure.pi μi) ∧ ∫ x, φ (e x) ∂Measure.pi μi = tensorOp L φ p
  refine leviSpan_induction (p := fun φ => Integrable (φ ∘ e) (Measure.pi μi) ∧
    ∫ x, φ (e x) ∂Measure.pi μi = tensorOp L φ p) (fun u hu => ?_) ?_ ?_ ?_ hφ
  · let f (i : Fin (C₀).length) (x : InversionCoordinates (S₀ i) Fin.revPerm → F) :=
      u i (innerRadicalPoint n k i x * p i)
    have hf (i : Fin (C₀).length) : Integrable (f i) (μi i) := (hA i ⟨u i, hu i⟩ (p i)).1
    have he (i : Fin (C₀).length) : ∫ x, f i x ∂μi i = L i (u i) (p i) := by
      change ∫ x, f i x ∂μi i = extendLinear (inducedKFinite (segmentInnerData n k π i) (v i))
        ((inducedKFinite (permutedBlocks Fin.revPerm (segmentInnerData n k π i))
          (permutedParameter Fin.revPerm (v i))).subtype.comp (A i).val) (u i) (p i)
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

omit [RCLike F] in
private theorem segmentReversalCoordinateFunctions_symm_apply
    (x : ∀ i, InversionCoordinates (S₀ i) Fin.revPerm → F) (i : Fin m)
    (q : InversionCoordinates (S₀ i) Fin.revPerm) :
    (segmentReversalCoordinateFunctions F n k).symm x (segmentInversionCoordinatesEquiv n k ⟨i, q⟩) =
      x i q := by
  change x ((segmentInversionCoordinatesEquiv n k).symm
      (segmentInversionCoordinatesEquiv n k ⟨i, q⟩)).1
    ((segmentInversionCoordinatesEquiv n k).symm (segmentInversionCoordinatesEquiv n k ⟨i, q⟩)).2 = _
  rw [Equiv.symm_apply_apply]

/-- The scalar function integrated by the full reversal. -/
def segmentReversalIntegrand {F : Type} [RCLike F] {m : ℕ} (n k : Fin m → ℕ)
    (f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)
    (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F)
    (x : InversionCoordinates (segmentShape n k) (segmentReversal k) → F) : ℂ :=
  f ((weylRepresentative F (segmentShape n k) (segmentReversal k))⁻¹ *
    inversionRadical F (segmentShape n k) (segmentReversal k) x * g)

/-- The scalar integral defining the full reversal. -/
def segmentReversalIntegral {F : Type} [RCLike F] [MeasurableSpace F] (μ : AdditiveHaarMeasure F)
    {m : ℕ} (n k : Fin m → ℕ)
    (f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)
    (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F) : ℂ :=
  ∫ x, segmentReversalIntegrand n k f g x ∂Measure.pi fun _ => μ.measure

/-- The slice formula for the convergent unnormalized segment reversal integral. -/
def SegmentReversalSliceIntegralStatement : Prop :=
  ∀ (F : Type) [RCLike F] [MeasurableSpace F] (μ : AdditiveHaarMeasure F) [SigmaFinite μ.measure]
    (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1))
    (v : ∀ i, Fin (k i + 1) → ℂ) (s : Fin m → ℂ),
    ∀ (A : ∀ i, SegmentInnerReversalMap n k π v i),
      (∀ i, IsIntertwiningIntegral (B := segmentRefinement n k i)
        μ Fin.revPerm (segmentInnerData n k π i) (v i) (A i)) →
      ∀ (f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)
        (z : unitaryCompact F (∑ i, (k i + 1) * (n i + 1))),
        slice (segmentBlockShape n k) s f z.val ∈ leviSpan
          (fun i => inducedKFinite (segmentInnerData n k π i) (v i)) →
        (∀ p : (segmentBlockShape n k).Levi F, Integrable
          (segmentReversalIntegrand n k f ((segmentBlockShape n k).leviEmbedding F p * z.val))
          (Measure.pi fun _ => μ.measure)) ∧
        slice (segmentBlockShape n k) s (segmentReversalIntegral μ n k f) z.val =
          tensorOp (extendSegmentInnerReversal n k π v A) (slice (segmentBlockShape n k) s f z.val)

set_option maxHeartbeats 2400000 in
theorem segmentReversalSliceIntegral : SegmentReversalSliceIntegralStatement := by
  intro F _ _ μ _ m n k π v s A hA f z hf
  let C := segmentBlockShape n k
  let D := segmentShape n k
  let τ := segmentReversal k
  let e := segmentReversalCoordinateFunctions F n k
  let μ₀ := Measure.pi fun _ : InversionCoordinates D τ => μ.measure
  let μ₁ := Measure.pi fun i : Fin m =>
    Measure.pi fun _ : InversionCoordinates (segmentRefinement n k i) Fin.revPerm => μ.measure
  have h (p : C.Levi F) :
      Integrable (segmentReversalIntegrand n k f (C.leviEmbedding F p * z.val)) μ₀ ∧
      slice C s (segmentReversalIntegral μ n k f) z.val p =
        tensorOp (extendSegmentInnerReversal n k π v A) (slice C s f z.val) p := by
    let X := segmentReversalIntegrand n k f (C.leviEmbedding F p * z.val)
    have hF (y : ∀ i, InversionCoordinates (segmentRefinement n k i) Fin.revPerm → F) :
        (inducingCharacter C s p)⁻¹ * X (e.symm y) =
          slice C s f z.val (fun i => innerRadicalPoint n k i (y i) * p i) := by
      let b : C.Levi F := fun i => innerRadicalPoint n k i (y i)
      have hx (i : Fin m) : (fun q => e.symm y (segmentInversionCoordinatesEquiv n k ⟨i, q⟩)) = y i :=
        funext fun q => segmentReversalCoordinateFunctions_symm_apply n k y i q
      have hm : (weylRepresentative F D τ)⁻¹ * inversionRadical F D τ (e.symm y) =
          C.leviEmbedding F b := by
        dsimp only [D, τ]
        rw [weylRepresentative_segmentReversal (F := F), inversionRadical_segmentReversal (F := F)]
        simp only [hx, ← map_inv, ← map_mul]
        rfl
      have hχ : inducingCharacter C s (b * p) = inducingCharacter C s p := by
        rw [inducingCharacter_mul, show inducingCharacter C s b = 1 from
          inducingCharacter_innerRadicalPoint n k s y, one_mul]
      change (inducingCharacter C s p)⁻¹ *
        f ((weylRepresentative F D τ)⁻¹ * inversionRadical F D τ (e.symm y) *
          (C.leviEmbedding F p * z.val)) = slice C s f z.val (b * p)
      rw [hm, ← mul_assoc, ← map_mul, slice]
      exact congrArg (fun c : ℂ => c⁻¹ * f (C.leviEmbedding F (b * p) * z.val)) hχ.symm
    obtain ⟨hI, hEval⟩ := innerReversal_tensorIntegral n k μ π v A hA p hf
    have hPres : MeasurePreserving e.symm μ₁ μ₀ :=
      (measurePreserving_segmentReversalCoordinateFunctions n k μ.measure).symm
    refine ⟨?_, ?_⟩
    · have h : Integrable (fun y => (inducingCharacter C s p)⁻¹ * X (e.symm y)) μ₁ :=
        hI.congr (Filter.Eventually.of_forall fun y => (hF y).symm)
      have hScaled := h.const_mul (inducingCharacter C s p)
      apply (hPres.integrable_comp_emb e.symm.measurableEmbedding).mp
      change Integrable (fun y => X (e.symm y)) μ₁
      simpa only [← mul_assoc, mul_inv_cancel₀ (inducingCharacter_ne_zero s p), one_mul] using hScaled
    · change (inducingCharacter C s p)⁻¹ * (∫ x, X x ∂μ₀) = _
      rw [← hPres.integral_comp' X, ← integral_const_mul]
      change (∫ y, (inducingCharacter C s p)⁻¹ * X (e.symm y) ∂μ₁) = _
      exact (integral_congr_ae (Filter.Eventually.of_forall hF)).trans hEval
  exact ⟨fun p => (h p).1, funext fun p => (h p).2⟩

end Langlands.NormalizedIntertwining.Archimedean
