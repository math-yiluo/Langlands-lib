import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.CuspForm
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Transport of cuspidal tests along a ring isomorphism -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory QuotientIntegration GeneralLinear

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing R] [IsTopologicalRing S]
  {n : ℕ} (e : R ≃+* S) (he : Continuous e) (he' : Continuous e.symm)

omit [IsTopologicalRing R] [IsTopologicalRing S] in
private theorem mem_blockUnipotent_ringEquiv_iff (B : BlockShape n) (g : GeneralLinear n R) :
    generalLinearRingEquiv e he he' g ∈ B.unipotentSubgroup S ↔
      g ∈ B.unipotentSubgroup R := by
  simp only [BlockShape.mem_unipotentSubgroup_iff, BlockShape.mem_parabolic_iff,
    generalLinearRingEquiv_apply_apply]
  have hdiag (i : Fin B.length) (a b : Fin (B.size i)) :
      e (if a = b then (1 : R) else 0) = if a = b then (1 : S) else 0 := by
    split <;> simp
  constructor
  · rintro ⟨hL, hD⟩
    refine ⟨fun i j a b h => e.injective ?_, fun i a b => e.injective ?_⟩
    · rw [hL i j a b h, map_zero]
    · rw [hD i a b, hdiag]
  · rintro ⟨hL, hD⟩
    refine ⟨fun i j a b h => ?_, fun i a b => ?_⟩
    · rw [hL i j a b h, map_zero]
    · rw [hD i a b, hdiag]

/-- A bicontinuous coefficient isomorphism preserves vanishing of constant terms
under pullback, with the two-sided translates and all Haar measures. -/
theorem hasVanishingConstantTerms_comp_ringEquiv {f : GeneralLinear n S → ℂ}
    (hf : HasVanishingConstantTerms f) :
    HasVanishingConstantTerms (f ∘ generalLinearRingEquiv e he he') := by
  let : MeasurableSpace (GeneralLinear n R) := borel _
  let : BorelSpace (GeneralLinear n R) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear n S) := borel _
  let : BorelSpace (GeneralLinear n S) := ⟨rfl⟩
  intro B hB μ hμ
  let κ : GeneralLinear n R ≃ₜ* GeneralLinear n S := generalLinearRingEquiv e he he'
  let b := subgroupContinuousMulEquiv κ (B.unipotentSubgroup R) (B.unipotentSubgroup S)
    (mem_blockUnipotent_ringEquiv_iff e he he' B)
  obtain ⟨hI, hZ⟩ := hf B hB (μ.map b) (b.isHaarMeasure_map μ)
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · change Integrable (fun a : B.unipotentSubgroup R => f (κ (x * a.val * y))) μ
    simp only [map_mul]
    exact (integrable_map_equiv b.toHomeomorph.toMeasurableEquiv
      (fun a : B.unipotentSubgroup S => f (κ x * a.val * κ y))).mp (hI (κ x) (κ y))
  · change ∫ a : B.unipotentSubgroup R, f (κ (x * a.val * y)) ∂μ = 0
    simp only [map_mul]
    exact (integral_map_equiv b.toHomeomorph.toMeasurableEquiv
      (fun a : B.unipotentSubgroup S => f (κ x * a.val * κ y))).symm.trans (hZ (κ x) (κ y))

end Langlands.BaseChange
