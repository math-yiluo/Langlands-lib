import Langlands.BaseChange.CuspForm
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.Group.GL.UnipotentEntries
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Transport of vanishing constant terms across a coefficient isomorphism -/

noncomputable section

universe u v

open MeasureTheory Langlands.QuotientIntegration

namespace Langlands.BaseChange

open Langlands.HarmonicAnalysis

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing R] [IsTopologicalRing S]
  {n : ℕ}

omit [IsTopologicalRing R] [IsTopologicalRing S] in
/-- The entrywise isomorphism of point groups preserves each block unipotent radical. -/
theorem generalLinearRingEquiv_mem_unipotentSubgroup_iff
    (e : R ≃+* S) (he : Continuous e) (he' : Continuous e.symm)
    (B : GeneralLinear.BlockShape n) (g : GeneralLinear n R) :
    generalLinearRingEquiv e he he' g ∈ B.unipotentSubgroup S ↔ g ∈ B.unipotentSubgroup R := by
  rw [B.mem_unipotentSubgroup_iff_sub_one_mem S S, B.mem_unipotentSubgroup_iff_sub_one_mem R R,
    B.mem_upperBlocks, B.mem_upperBlocks]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  rw [Matrix.sub_apply, sub_eq_zero, Matrix.sub_apply, sub_eq_zero,
    generalLinearRingEquiv_apply_apply]
  have h : e ((1 : Matrix (Fin n) (Fin n) R) (B.indexEquiv i) (B.indexEquiv j)) =
      (1 : Matrix (Fin n) (Fin n) S) (B.indexEquiv i) (B.indexEquiv j) := by
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  rw [← h]
  exact e.injective.eq_iff

/-- Pulling a function back across a topological ring isomorphism preserves vanishing
constant terms, including integrability on every translated radical. -/
def CuspFormFieldTransportStatement : Prop :=
  ∀ (e : R ≃+* S) (he : Continuous e) (he' : Continuous e.symm)
    (f : GeneralLinear n S → ℂ), HasVanishingConstantTerms f →
      HasVanishingConstantTerms (fun g => f (generalLinearRingEquiv e he he' g))

theorem cuspFormFieldTransport : CuspFormFieldTransportStatement (R := R) (S := S) (n := n) := by
  intro e he he' f hf
  let _ : MeasurableSpace (GeneralLinear n R) := borel _
  let _ : MeasurableSpace (GeneralLinear n S) := borel _
  let _ : BorelSpace (GeneralLinear n R) := ⟨rfl⟩
  let _ : BorelSpace (GeneralLinear n S) := ⟨rfl⟩
  intro B hB μ hμ
  let κ := generalLinearRingEquiv (n := n) e he he'
  let a := subgroupContinuousMulEquiv κ (B.unipotentSubgroup R) (B.unipotentSubgroup S)
    (generalLinearRingEquiv_mem_unipotentSubgroup_iff e he he' B)
  let : μ.IsHaarMeasure := hμ
  let ν := μ.map a
  have hν : ν.IsHaarMeasure := a.isHaarMeasure_map μ
  obtain ⟨hi, hz⟩ := hf B hB ν hν
  have hp : MeasurePreserving a μ ν := ⟨a.continuous.measurable, rfl⟩
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · change Integrable (fun u : B.unipotentSubgroup R => f (κ (x * (u : GeneralLinear n R) * y))) μ
    simp only [map_mul]
    change Integrable ((fun u : B.unipotentSubgroup S =>
      f (κ x * (u : GeneralLinear n S) * κ y)) ∘ a) μ
    exact (hp.integrable_comp_emb a.toHomeomorph.measurableEmbedding).mpr (hi (κ x) (κ y))
  · change ∫ u : B.unipotentSubgroup R, f (κ (x * (u : GeneralLinear n R) * y)) ∂μ = 0
    simp only [map_mul]
    exact (hp.integral_comp a.toHomeomorph.measurableEmbedding
      (fun u : B.unipotentSubgroup S => f (κ x * (u : GeneralLinear n S) * κ y))).trans
      (hz (κ x) (κ y))

end Langlands.BaseChange
