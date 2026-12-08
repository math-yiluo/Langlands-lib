import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRotationIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedCompactPairing

/-! # Infinitesimal invariance of the compact integral pairing -/

noncomputable section

open scoped TensorProduct Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π π' : Blocks F B}
  {s : Fin B.length → ℂ}
  [MeasurableSpace (unitaryCompact F N)] [OpensMeasurableSpace (unitaryCompact F N)]
  [MeasurableMul (unitaryCompact F N)] (μ : Measure (unitaryCompact F N))
  [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- Real Lie algebra directions act skew-adjointly for the compact integral of invariant
  Levi pairings at conjugate-opposite exponents. -/
theorem inducedCompactPairing_lie
    {Q : ∀ i, (π i).KFinite →ₗ⋆[ℂ] (π' i).KFinite →ₗ[ℂ] ℂ}
    {H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ}
    (hH : ∀ v w, H (kFiniteProduct π v) (kFiniteProduct π' w) = ∏ i, Q i (v i) (w i))
    (hQ : ∀ i (X : Matrix (Fin (B.size i)) (Fin (B.size i)) F) v w,
      Q i ((π i).gkLie (1 ⊗ₜ X) v) w + Q i v ((π' i).gkLie (1 ⊗ₜ X) w) = 0)
    (X : Matrix (Fin N) (Fin N) F) (f : inducedKFinite π s)
    (g : inducedKFinite π' (fun i => -star (s i))) :
    inducedCompactPairing μ H (inducedLie π s (1 ⊗ₜ X) f) g +
      inducedCompactPairing μ H f (inducedLie π' (fun i => -star (s i)) (1 ⊗ₜ X) g) = 0 := by
  let t := fun i => -star (s i)
  let f' := inducedLie π s (1 ⊗ₜ X) f
  let g' := inducedLie π' t (1 ⊗ₜ X) g
  have hf : Integrable (fun k => H (compactRestriction f' k) (compactRestriction g k)) μ :=
    integrable_slice_pairing μ H f' g
  have hg : Integrable (fun k => H (compactRestriction f k) (compactRestriction g' k)) μ :=
    integrable_slice_pairing μ H f g'
  change inducedCompactPairing μ H f' g + inducedCompactPairing μ H f g' = 0
  rw [inducedCompactPairing_apply, inducedCompactPairing_apply, ← integral_add hf hg]
  change (∫ k : unitaryCompact F N, H (slice B s f'.val k) (compactRestriction g k) +
    H (compactRestriction f k) (slice B t g'.val k) ∂μ) = 0
  obtain ⟨ψ, hψ, hψK⟩ := exists_smooth_leviPairing_extension (H := H) f g
  have hf' : f'.val = rightDerivative (matrixModel F N) X f.val :=
    kFiniteLie_one_tmul_apply_coe ..
  have hg' : g'.val = rightDerivative (matrixModel F N) X g.val :=
    kFiniteLie_one_tmul_apply_coe ..
  rw [hf', hg']
  apply Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun k =>
    leviPairing_rightDerivative_split hH hQ f g hψ hψK X k))
  exact integral_modularTrace_add_compactPart μ hψ B X

end Langlands.NormalizedIntertwining.Archimedean
