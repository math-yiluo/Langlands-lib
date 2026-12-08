import Langlands.Representation.Archimedean.SmoothKFiniteAdmissibility
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedPairingDerivative
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducingCharacterDerivative

/-! # The split of the infinitesimal induced pairing -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}
  {π π' : Blocks F B} {s t : Fin B.length → ℂ}
  {H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ}

/-- The derivative of the parabolic modulus on the diagonal blocks. -/
def parabolicModularTrace (B : BlockShape N) (Y : Matrix (Fin N) (Fin N) F) : ℝ :=
  ∑ i, (Module.finrank ℝ F : ℝ) * RCLike.re (diagBlock B Y i).trace *
    (2 * blockHalfExponent B.size i)

/-- The adjoint action of a compact element on a real Lie algebra direction. -/
def compactConjugate (X : Matrix (Fin N) (Fin N) F) (k : unitaryCompact F N) :
    Matrix (Fin N) (Fin N) F :=
  (k.val : Matrix (Fin N) (Fin N) F) * X * (↑(k.val⁻¹) : Matrix (Fin N) (Fin N) F)

private theorem inducingDerivative_add_star (s : Fin B.length → ℂ)
    (Y : Matrix (Fin N) (Fin N) F) :
    star (∑ i, (((Module.finrank ℝ F : ℝ) * RCLike.re (diagBlock B Y i).trace : ℝ) : ℂ) *
        (s i + (blockHalfExponent B.size i : ℂ))) +
      (∑ i, (((Module.finrank ℝ F : ℝ) * RCLike.re (diagBlock B Y i).trace : ℝ) : ℂ) *
        (-star (s i) + (blockHalfExponent B.size i : ℂ))) =
      (parabolicModularTrace B Y : ℂ) := by
  change starRingEnd ℂ _ + _ = _
  rw [map_sum, ← Finset.sum_add_distrib, parabolicModularTrace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_add, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- The compact integral's scalar integrand extends smoothly to the general linear group by
  a finite sum of products of translated scalar coefficients. -/
theorem exists_smooth_leviPairing_extension (f : inducedKFinite π s) (g : inducedKFinite π' t) :
    ∃ ψ : Langlands.GeneralLinear N F → ℂ,
      ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ ψ ∧
      ∀ k : unitaryCompact F N, ψ k = H (compactRestriction f k) (compactRestriction g k) := by
  obtain ⟨ι, _, x, e, hf⟩ := exists_slice_expansion f
  obtain ⟨κ, _, y, p, hg⟩ := exists_slice_expansion g
  refine ⟨fun z => ∑ i, ∑ j, (star (f.val (x i * z)) * g.val (y j * z)) * H (e i) (p j),
    ?_, fun k => ?_⟩
  · have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (star : ℂ → ℂ) :=
      Complex.conjCLE.contDiff.contMDiff
    exact contMDiff_finsetSum fun i _ => contMDiff_finsetSum fun j _ =>
      contMDiff_mul_fun
        (contMDiff_mul_fun (hs.comp (f.2.1.1.comp contMDiff_mul_left))
          (g.2.1.1.comp contMDiff_mul_left))
        contMDiff_const
  · change _ = H (slice B s f.val k) (slice B t g.val k)
    rw [hf k, hg k, leviPairing_expansions]

/-- A smooth scalar function differentiates along a left compact exponential using the
  tangent `W * k` in matrix coordinates. -/
theorem hasDerivAt_left_expCurve {ψ : Langlands.GeneralLinear N F → ℂ}
    (hψ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ ψ)
    (W : Matrix (Fin N) (Fin N) F) (k : Langlands.GeneralLinear N F) :
    HasDerivAt (fun r => ψ (expCurve F W r * k))
      (fderiv ℝ (unitsExtension ψ) (k : Matrix (Fin N) (Fin N) F)
        (W * (k : Matrix (Fin N) (Fin N) F))) 0 := by
  have hd := (contDiffAt_unitsExtension hψ k).differentiableAt (by simp)
  have he := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_expCurve W).mul_const (k : Matrix (Fin N) (Fin N) F)) (by simp [expCurve_zero])
  refine he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  rw [Function.comp_apply, ← Units.val_mul, unitsExtension_val]

private theorem inducedRep_val_compact (f : inducedKFinite π s) (k : unitaryCompact F N) :
    (inducedRep π s (unitaryCompactMatrix F N k) f).val =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k.val f.val := by
  change Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
    (Unitary.toUnits (unitaryCompactMatrix F N k)) f.val = _
  rw [toUnits_unitaryCompactMatrix]

private theorem slice_inducedRep_compact (f : inducedKFinite π s)
    (k : unitaryCompact F N) (h : Langlands.GeneralLinear N F) :
    slice B s (inducedRep π s (unitaryCompactMatrix F N k) f).val h =
      slice B s f.val (h * k.val) := by
  rw [inducedRep_val_compact]
  funext m
  change _ * f.val (B.leviEmbedding F m * h * k.val) = _
  rw [mul_assoc]
  rfl

private theorem slice_rightDerivative_compact_translate (f : inducedKFinite π s)
    (X : Matrix (Fin N) (Fin N) F) (k : unitaryCompact F N) :
    slice B s (rightDerivative (matrixModel F N) X f.val) k =
      slice B s (rightDerivative (matrixModel F N) (compactConjugate X k)
        (inducedRep π s (unitaryCompactMatrix F N k) f).val) 1 := by
  rw [slice_eq_slice_rightTranslation, rightTranslation_rightDerivative f.2.1.1,
    inducedRep_val_compact]
  rfl

/-- The two differentiated Levi slices pair to the sum of the modulus term and the
  directional derivative in the skew-Hermitian part of the conjugated tangent. -/
theorem leviPairing_rightDerivative_split
    {Q : ∀ i, (π i).KFinite →ₗ⋆[ℂ] (π' i).KFinite →ₗ[ℂ] ℂ}
    (hH : ∀ v w, H (kFiniteProduct π v) (kFiniteProduct π' w) = ∏ i, Q i (v i) (w i))
    (hQ : ∀ i (X : Matrix (Fin (B.size i)) (Fin (B.size i)) F) v w,
      Q i ((π i).gkLie (1 ⊗ₜ X) v) w + Q i v ((π' i).gkLie (1 ⊗ₜ X) w) = 0)
    (f : inducedKFinite π s) (g : inducedKFinite π' (fun i => -star (s i)))
    {ψ : Langlands.GeneralLinear N F → ℂ} (hψ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ ψ)
    (hψK : ∀ k : unitaryCompact F N, ψ k = H (compactRestriction f k) (compactRestriction g k))
    (X : Matrix (Fin N) (Fin N) F) (k : unitaryCompact F N) :
    H (slice B s (rightDerivative (matrixModel F N) X f.val) k) (compactRestriction g k) +
      H (compactRestriction f k)
        (slice B (fun i => -star (s i)) (rightDerivative (matrixModel F N) X g.val) k) =
      (parabolicModularTrace B (compactConjugate X k) : ℂ) * ψ k +
        fderiv ℝ (unitsExtension ψ) (k.val : Matrix (Fin N) (Fin N) F)
          (compactPart B (compactConjugate X k) * (k.val : Matrix (Fin N) (Fin N) F)) := by
  let t := fun i => -star (s i)
  let fₖ := inducedRep π s (unitaryCompactMatrix F N k) f
  let gₖ := inducedRep π' t (unitaryCompactMatrix F N k) g
  let Y := compactConjugate X k
  let W := compactPart B Y
  let Z := Y - W
  have hZ : Z.BlockTriangular B.coordinateBlock := blockTriangular_sub_compactPart B Y
  have hW : W ∈ skewAdjoint (Matrix (Fin N) (Fin N) F) := compactPart_mem_skewAdjoint B Y
  have hφ : slice B s fₖ.val 1 = compactRestriction f k := by
    change slice B s (inducedRep π s (unitaryCompactMatrix F N k) f).val 1 = slice B s f.val k
    rw [slice_inducedRep_compact, one_mul]
  have hγ : slice B t gₖ.val 1 = compactRestriction g k := by
    change slice B t (inducedRep π' t (unitaryCompactMatrix F N k) g).val 1 = slice B t g.val k
    rw [slice_inducedRep_compact, one_mul]
  let D (A : Matrix (Fin N) (Fin N) F) :=
    H (slice B s (rightDerivative (matrixModel F N) A fₖ.val) 1) (slice B t gₖ.val 1) +
      H (slice B s fₖ.val 1) (slice B t (rightDerivative (matrixModel F N) A gₖ.val) 1)
  have hsplit : D Y = D Z + D W := by
    conv_lhs => rw [show Y = Z + W from (sub_add_cancel Y W).symm]
    simp only [D, rightDerivative_add_left, ← sliceLinear_apply, map_add, LinearMap.add_apply]
    abel
  have hZ' : D Z = (parabolicModularTrace B Y : ℂ) * ψ k := by
    have hd := leviPairing_rightDerivative_parabolic hH hQ fₖ gₖ hZ
      (hasDerivAt_inducingCharacter_leviExpCurve s hZ)
      (hasDerivAt_inducingCharacter_leviExpCurve t hZ)
    have hc : parabolicModularTrace B Z = parabolicModularTrace B Y := by
      unfold parabolicModularTrace
      refine Finset.sum_congr rfl fun i _ => ?_
      have he : diagBlock B Z i = diagBlock B Y i := by
        ext a b
        exact sub_compactPart_index B Y i a b
      rw [he]
    change D Z = _ at hd
    rw [hd]
    change (star (∑ i, _) + ∑ i, _) * _ = _
    rw [inducingDerivative_add_star s Z, hc, hφ, hγ, hψK]
  have hW' : D W = fderiv ℝ (unitsExtension ψ) (k.val : Matrix (Fin N) (Fin N) F)
      (W * (k.val : Matrix (Fin N) (Fin N) F)) := by
    have hcurve (r : ℝ) :
        ψ (expCurve F W r * k.val) =
          H (slice B s fₖ.val (expCurve F W r)) (slice B t gₖ.val (expCurve F W r)) := by
      let a : unitaryCompact F N := ⟨expCurve F W r, expCurve_mem_unitaryCompact hW r⟩
      exact (hψK (a * k)).trans (by rw [slice_inducedRep_compact, slice_inducedRep_compact]; rfl)
    exact (hasDerivAt_leviPairing_compact (H := H) fₖ gₖ hW).unique
      ((hasDerivAt_left_expCurve hψ W k).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => (hcurve r).symm))
  rw [slice_rightDerivative_compact_translate, slice_rightDerivative_compact_translate, ← hφ, ← hγ]
  change D Y = _
  rw [hsplit, hZ', hW']

end Langlands.NormalizedIntertwining.Archimedean
