import Langlands.Stabilization.Local.Weighted.WeightedActionStatement
import Langlands.Stabilization.Local.Weighted.EndoscopicConjugacyProof

/-! # Invariance and vanishing of the sum under source automorphisms -/

open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w x y

namespace Langlands.Stabilization.Local.Weighted

/-- MW II.1.13: the endoscopic weighted sum on the allowed subspace is invariant under the
source automorphisms, under normalized finite combinations of translates, and vanishes on
the span of the translation differences. -/
theorem weightedActionLaws : WeightedActionLaws.{u, v, w, x, y} := by
  intro A B W _ _ ι _ E m S U H _ ρ datum h I
  let weight := fun d : Σ L : TwistedMatrixLGroup W, Σ a : W → ComplexGL L.n,
      EndoscopicDatum L a => endoscopicFactor d.2.2.IsElliptic m (matrixCenterIndex d.2.2)
  have hi (x : H) (δ : U) : I (ρ x δ) = I δ := by
    obtain ⟨σ, hσ⟩ := h x
    apply LinearMap.ext
    intro f
    simp only [I, endoscopicWeighted, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.dualMap_apply]
    symm
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    obtain ⟨⟨D', hd, a, ha⟩, e, hT, hS⟩ := hσ i
    have hw : weight (datum i) = weight (datum (σ i)) := by
      rw [hd]
      exact (endoscopicConjugacyLaws W _ _ (E i).datum a).2 D' ha |>.2.2 m
    change weight (datum i) • S i δ ((E i).transfer f) =
      weight (datum (σ i)) • S (σ i) (ρ x δ) ((E (σ i)).transfer f)
    rw [← hT f, hS, hw]
  refine ⟨hi, ?_, ?_⟩
  · intro s c hc δ
    have he : I (∑ x ∈ s, c x • ρ x δ) = I δ := by
      simp only [map_sum, map_smul, hi, ← Finset.sum_smul, hc, one_smul]
    exact ⟨he, fun hz => by rw [← he, hz, map_zero]⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, δ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hi, sub_self]

end Langlands.Stabilization.Local.Weighted
