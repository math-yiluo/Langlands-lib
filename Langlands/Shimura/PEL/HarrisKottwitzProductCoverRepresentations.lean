import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.FiniteVectors
import Langlands.Shimura.PEL.HarrisKottwitzProductCentralCover
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Restricting Harris actions to the determinant-one product -/

noncomputable section

open Langlands.Archimedean MeasureTheory Topology
open scoped ENNReal InnerProductSpace

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

set_option quotPrecheck false in
local notation "G" => ↥(harrisArchimedeanInvolution n I d).unitary
local notation "S" => HarrisDetOneProduct n d

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Restriction of a Harris bounded action to the determinant-one product. -/
abbrev harrisDetOneProductRestrict (π : G →* (V →L[ℂ] V)) : S →* (V →L[ℂ] V) :=
  π.comp (harrisSignatureDetOneProductInclusion n d)

variable (π : ↥(harrisArchimedeanInvolution n I d).unitary →* (V →L[ℂ] V))
  {c : (I → Circle) → ℂ}
  (hscalar : ∀ (z : I → Circle) (v : V), π (harrisSignatureCircleScalar n d z) v = c z • v)

include hscalar

theorem harrisSignatureCentralCover_action_apply (z : I → Circle) (s : S) (v : V) :
    π (harrisSignatureCentralCover n d (z, s)) v =
      c z • harrisDetOneProductRestrict π s v := by
  rw [harrisSignatureCentralCover_eq_mul, map_mul]
  exact hscalar z (π (harrisSignatureDetOneProductInclusion n d s) v)

/-- Joint continuity is tested on the determinant-one product for a continuous scalar action. -/
theorem isContinuousRepresentation_harrisDetOneProductRestrict_iff
    (hn : 0 < n) (hc : Continuous c) :
    IsContinuousRepresentation (harrisDetOneProductRestrict π) ↔
      IsContinuousRepresentation π := by
  constructor
  · intro h
    have hQ := (isOpenQuotientMap_harrisSignatureCentralCover n d hn).prodMap
      (IsOpenQuotientMap.id (X := V))
    apply hQ.isQuotientMap.continuous_iff.mpr
    change Continuous fun p : ((I → Circle) × S) × V =>
      π (harrisSignatureCentralCover n d p.1) p.2
    change Continuous (fun q : S × V => harrisDetOneProductRestrict π q.1 q.2) at h
    have hproj : Continuous (fun p : ((I → Circle) × S) × V => (p.1.2, p.2)) :=
      (continuous_snd.comp continuous_fst).prodMk continuous_snd
    have hcont := h.comp hproj
    have hact (q : ((I → Circle) × S) × V) :
        π (harrisSignatureCentralCover n d q.1) q.2 =
          c q.1.1 • harrisDetOneProductRestrict π q.1.2 q.2 :=
      harrisSignatureCentralCover_action_apply π hscalar q.1.1 q.1.2 q.2
    simp only [hact]
    exact (hc.comp (continuous_fst.comp continuous_fst)).smul hcont
  · intro h
    exact h.comp (((continuous_harrisSignatureDetOneProductInclusion n d).comp
      continuous_fst).prodMk continuous_snd)

/-- The determinant-one and full actions have the same closed invariant subspaces. -/
theorem isTopologicallyIrreducible_harrisDetOneProductRestrict_iff (hn : 0 < n) :
    IsTopologicallyIrreducible (harrisDetOneProductRestrict π) ↔
      IsTopologicallyIrreducible π := by
  constructor
  · rintro ⟨hV, h⟩
    exact ⟨hV, fun W hW hstable => h W hW fun g v hv =>
      hstable (harrisSignatureDetOneProductInclusion n d g) v hv⟩
  · rintro ⟨hV, h⟩
    refine ⟨hV, fun W hW hstable => h W hW ?_⟩
    intro g v hv
    obtain ⟨⟨z, s⟩, rfl⟩ := (isOpenQuotientMap_harrisSignatureCentralCover n d hn).surjective g
    rw [harrisSignatureCentralCover_action_apply π hscalar]
    exact W.smul_mem _ (hstable s v hv)

/-- For a fixed scalar action, intertwining is tested on the determinant-one product. -/
theorem harrisDetOneProductRestrict_intertwines_iff {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] (hn : 0 < n) (τ : G →* (W →L[ℂ] W))
    (hscalar' : ∀ (z : I → Circle) (w : W), τ (harrisSignatureCircleScalar n d z) w = c z • w)
    (T : V →ₗ[ℂ] W) :
    (∀ s v, T (harrisDetOneProductRestrict π s v) = harrisDetOneProductRestrict τ s (T v)) ↔
      (∀ g v, T (π g v) = τ g (T v)) := by
  constructor
  · intro h g v
    obtain ⟨⟨z, s⟩, rfl⟩ := (isOpenQuotientMap_harrisSignatureCentralCover n d hn).surjective g
    rw [harrisSignatureCentralCover_action_apply π hscalar,
      harrisSignatureCentralCover_action_apply τ hscalar', map_smul, h]
  · exact fun h g v => h (harrisSignatureDetOneProductInclusion n d g) v

omit hscalar in
theorem mem_harrisDetOneProduct_comap_of_cover_mem (K : Subgroup G)
    (hK : ∀ z, harrisSignatureCircleScalar n d z ∈ K) {z : I → Circle} {s : S}
    (hs : harrisSignatureCentralCover n d (z, s) ∈ K) :
    s ∈ K.comap (harrisSignatureDetOneProductInclusion n d) := by
  change harrisSignatureDetOneProductInclusion n d s ∈ K
  have h := K.mul_mem (K.inv_mem (hK z)) hs
  rwa [harrisSignatureCentralCover_eq_mul, inv_mul_cancel_left] at h

/-- Restriction to determinant one preserves the orbit spans for a subgroup containing
the scalar circles. -/
theorem orbitSpan_harrisDetOneProductRestrict (hn : 0 < n) (K : Subgroup G)
    (hK : ∀ z, harrisSignatureCircleScalar n d z ∈ K) (v : V) :
    FiniteVectors.orbitSpan (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
      ((harrisDetOneProductRestrict π).comp
        (K.comap (harrisSignatureDetOneProductInclusion n d)).subtype)) v =
    FiniteVectors.orbitSpan (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
      (π.comp K.subtype)) v := by
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨g, rfl⟩
  · exact Submodule.subset_span
      ⟨⟨harrisSignatureDetOneProductInclusion n d g.val, g.property⟩, rfl⟩
  · obtain ⟨⟨z, s⟩, h⟩ := (isOpenQuotientMap_harrisSignatureCentralCover n d hn).surjective g.val
    change π g.val v ∈ _
    rw [← h, harrisSignatureCentralCover_action_apply π hscalar]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨⟨s, mem_harrisDetOneProduct_comap_of_cover_mem K hK (h ▸ g.property)⟩, rfl⟩

theorem finiteVectorSubmodule_harrisDetOneProductRestrict (hn : 0 < n) (K : Subgroup G)
    (hK : ∀ z, harrisSignatureCircleScalar n d z ∈ K) :
    (FiniteVectors.subrepresentation (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
      ((harrisDetOneProductRestrict π).comp
        (K.comap (harrisSignatureDetOneProductInclusion n d)).subtype))).toSubmodule =
    (FiniteVectors.subrepresentation (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
      (π.comp K.subtype))).toSubmodule := by
  ext v
  change Module.Finite ℂ (FiniteVectors.orbitSpan _ v) ↔
    Module.Finite ℂ (FiniteVectors.orbitSpan _ v)
  rw [orbitSpan_harrisDetOneProductRestrict π hscalar hn K hK v]

omit hscalar

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : ↥(harrisArchimedeanInvolution n I d).unitary →* (E →L[ℂ] E))
  (hscalarρ : ∀ (z : I → Circle) (x : E), ρ (harrisSignatureCircleScalar n d z) x = c z • x)
  (hc : ∀ z, ‖c z‖ = 1)

include hscalarρ hc

theorem harrisDetOneProductRestrict_unitary_iff (hn : 0 < n) :
    (∀ (s : S) (x y : E),
      ⟪harrisDetOneProductRestrict ρ s x, harrisDetOneProductRestrict ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) ↔
    (∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) := by
  constructor
  · intro h g x y
    obtain ⟨⟨z, s⟩, rfl⟩ := (isOpenQuotientMap_harrisSignatureCentralCover n d hn).surjective g
    have hz : (starRingEnd ℂ (c z)) * c z = 1 := by
      simpa only [hc z, Complex.ofReal_one, one_pow] using Complex.conj_mul' (c z)
    rw [harrisSignatureCentralCover_action_apply ρ hscalarρ z s x,
      harrisSignatureCentralCover_action_apply ρ hscalarρ z s y, inner_smul_left, inner_smul_right,
      ← mul_assoc, hz, one_mul, h s]
  · exact fun h s x y => h (harrisSignatureDetOneProductInclusion n d s) x y

variable [mG : MeasurableSpace ↥(harrisArchimedeanInvolution n I d).unitary]
  [BorelSpace ↥(harrisArchimedeanInvolution n I d).unitary]
  [mC : MeasurableSpace (I → Circle)] [BorelSpace (I → Circle)]
  [mS : MeasurableSpace (HarrisDetOneProduct n d)] [BorelSpace (HarrisDetOneProduct n d)]

include mG mC mS

/-- With a normalized scalar measure, matrix coefficients have the same integrability on
the determinant-one product and on the Harris group with the pushed-forward measure. -/
theorem harrisDetOneProductRestrict_matrixCoefficient_memLp_iff [Finite I] {p : ℝ≥0∞}
    (hρ : IsContinuousRepresentation ρ)
    (ν : Measure (I → Circle)) [IsProbabilityMeasure ν] (μ : Measure S) [SFinite μ] (x y : E) :
    MemLp (fun g : G => ⟪x, ρ g y⟫_ℂ) p
        (Measure.map (harrisSignatureCentralCover n d) (ν.prod μ)) ↔
      MemLp (fun s : S => ⟪x, harrisDetOneProductRestrict ρ s y⟫_ℂ) p μ := by
  let F := harrisSignatureCentralCover n d
  let f : G → ℂ := fun g => ⟪x, ρ g y⟫_ℂ
  let fS : S → ℂ := fun s => ⟪x, harrisDetOneProductRestrict ρ s y⟫_ℂ
  have hf : Continuous f :=
    continuous_const.inner (hρ.comp (continuous_id.prodMk continuous_const))
  have hF := (isProperMap_harrisSignatureCentralCover n d).continuous
  have hfS : Continuous fS := hf.comp (continuous_harrisSignatureDetOneProductInclusion n d)
  calc
    _ ↔ MemLp (f ∘ F) p (ν.prod μ) :=
      memLp_map_measure_iff hf.aestronglyMeasurable hF.measurable.aemeasurable
    _ ↔ MemLp (fS ∘ Prod.snd) p (ν.prod μ) := by
      refine memLp_congr_norm (hf.comp hF).aestronglyMeasurable
        (hfS.comp continuous_snd).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
      change ‖⟪x, ρ (F q) y⟫_ℂ‖ = ‖fS q.2‖
      rw [show ρ (F q) y = c q.1 • harrisDetOneProductRestrict ρ q.2 y from
        harrisSignatureCentralCover_action_apply ρ hscalarρ q.1 q.2 y,
        inner_smul_right, norm_mul, hc, one_mul]
    _ ↔ _ := by
      have h := memLp_map_measure_iff (p := p) hfS.aestronglyMeasurable
        (measurable_snd.aemeasurable (μ := ν.prod μ))
      rw [(measurePreserving_snd (μ := ν) (ν := μ)).map_eq] at h
      exact h.symm

end InnerProduct

end Langlands.Shimura.KottwitzReal
