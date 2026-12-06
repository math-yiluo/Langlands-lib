import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.FiniteVectors
import Langlands.Shimura.Unitary.SignatureUnitaryCentralCoverTopology
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Restricting scalar-central actions to the determinant-one group
-/

noncomputable section

namespace Langlands.Shimura

open Langlands.Archimedean MeasureTheory Topology
open scoped ENNReal InnerProductSpace

variable {n r : ℕ}

local notation "U" => signatureUnitary n r
local notation "S" => signatureDetOne n r

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Restriction of a signature unitary action along the determinant-one inclusion. -/
abbrev signatureDetOneRestrict (π : U →* (V →L[ℂ] V)) : S →* (V →L[ℂ] V) :=
  π.comp (signatureDetOne n r).subtype

variable (π : ↥(signatureUnitary n r) →* (V →L[ℂ] V)) {c : Circle → ℂ}
  (hscalar : ∀ (z : Circle) (v : V), π (signatureCircleScalar n r z) v = c z • v)

include hscalar

theorem signatureUnitaryCentralCover_action_apply (z : Circle) (g : S) (v : V) :
    π (signatureUnitaryCentralCover n r (z, g)) v = c z • signatureDetOneRestrict π g v := by
  rw [signatureUnitaryCentralCover_apply, map_mul]
  exact hscalar z (π g.val v)

/-- Joint continuity is equivalent on the two groups when the scalar action is continuous. -/
theorem isContinuousRepresentation_signatureDetOneRestrict_iff
    (hn : 0 < n) (hc : Continuous c) :
    IsContinuousRepresentation (signatureDetOneRestrict (n := n) (r := r) π) ↔
      IsContinuousRepresentation π := by
  constructor
  · intro h
    have hQ := (isOpenQuotientMap_signatureUnitaryCentralCover r hn).prodMap
      (IsOpenQuotientMap.id (X := V))
    apply hQ.isQuotientMap.continuous_iff.mpr
    change Continuous fun p : (Circle × S) × V =>
      π (signatureUnitaryCentralCover n r p.1) p.2
    have hcont : Continuous fun p : (Circle × S) × V =>
        signatureDetOneRestrict π p.1.2 p.2 :=
      h.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    convert (hc.comp (continuous_fst.comp continuous_fst)).smul hcont using 1
    ext p
    exact signatureUnitaryCentralCover_action_apply π hscalar p.1.1 p.1.2 p.2
  · intro h
    exact h.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- The two groups have the same closed invariant subspaces when the circle acts by scalars. -/
theorem isTopologicallyIrreducible_signatureDetOneRestrict_iff (hn : 0 < n) :
    IsTopologicallyIrreducible (signatureDetOneRestrict (n := n) (r := r) π) ↔
      IsTopologicallyIrreducible π := by
  constructor
  · rintro ⟨hV, h⟩
    exact ⟨hV, fun W hW hstable => h W hW fun g v hv => hstable g.val v hv⟩
  · rintro ⟨hV, h⟩
    refine ⟨hV, fun W hW hstable => h W hW ?_⟩
    intro g v hv
    obtain ⟨⟨z, s⟩, rfl⟩ := signatureUnitaryCentralCover_surjective n r hn g
    rw [signatureUnitaryCentralCover_action_apply π hscalar]
    exact W.smul_mem _ (hstable s v hv)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- For a fixed scalar action, an intertwiner for the determinant-one group also
intertwines the full signature unitary group. -/
theorem signatureDetOneRestrict_intertwines_iff (hn : 0 < n)
    (τ : U →* (W →L[ℂ] W))
    (hscalar' : ∀ z w, τ (signatureCircleScalar n r z) w = c z • w)
    (T : V →ₗ[ℂ] W) :
    (∀ g v, T (signatureDetOneRestrict π g v) = signatureDetOneRestrict τ g (T v)) ↔
      (∀ g v, T (π g v) = τ g (T v)) := by
  constructor
  · intro h g v
    obtain ⟨⟨z, s⟩, rfl⟩ := signatureUnitaryCentralCover_surjective n r hn g
    rw [signatureUnitaryCentralCover_action_apply π hscalar,
      signatureUnitaryCentralCover_action_apply τ hscalar', map_smul, h]
  · exact fun h g v => h g.val v

omit hscalar in
private theorem mem_signatureDetOne_comap_of_cover_mem (K : Subgroup U)
    (hK : ∀ z, signatureCircleScalar n r z ∈ K) {z : Circle} {s : S}
    (hs : signatureUnitaryCentralCover n r (z, s) ∈ K) :
    s ∈ K.comap (signatureDetOne n r).subtype := by
  change s.val ∈ K
  have h := K.mul_mem (K.inv_mem (hK z)) hs
  rwa [signatureUnitaryCentralCover_apply, inv_mul_cancel_left] at h

/-- Taking determinant one does not change the orbit span under a subgroup that
contains the scalar circle. -/
theorem orbitSpan_signatureDetOneRestrict (hn : 0 < n) (K : Subgroup U)
    (hK : ∀ z, signatureCircleScalar n r z ∈ K) (v : V) :
    FiniteVectors.orbitSpan (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
      ((signatureDetOneRestrict π).comp (K.comap (signatureDetOne n r).subtype).subtype)) v =
    FiniteVectors.orbitSpan (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
      (π.comp K.subtype)) v := by
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨g, rfl⟩
  · exact Submodule.subset_span ⟨⟨g.val.val, g.property⟩, rfl⟩
  · obtain ⟨⟨z, s⟩, h⟩ := signatureUnitaryCentralCover_surjective n r hn g.val
    change π g.val v ∈ _
    rw [← h, signatureUnitaryCentralCover_action_apply π hscalar]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨⟨s, mem_signatureDetOne_comap_of_cover_mem K hK (h ▸ g.property)⟩, rfl⟩

omit hscalar

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : ↥(signatureUnitary n r) →* (E →L[ℂ] E))
  (hscalarρ : ∀ (z : Circle) (x : E), ρ (signatureCircleScalar n r z) x = c z • x)
  (hc : ∀ z, ‖c z‖ = 1)

include hscalarρ hc

/-- If the scalar circle acts by unitary scalars, unitarity is detected on the
determinant-one subgroup. -/
theorem signatureDetOneRestrict_unitary_iff (hn : 0 < n) :
    (∀ (g : S) (x y : E),
      ⟪signatureDetOneRestrict ρ g x, signatureDetOneRestrict ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) ↔
    (∀ (g : U) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) := by
  constructor
  · intro h g x y
    obtain ⟨⟨z, s⟩, rfl⟩ := signatureUnitaryCentralCover_surjective n r hn g
    have hz : (starRingEnd ℂ (c z)) * c z = 1 := by
      simpa only [hc z, Complex.ofReal_one, one_pow] using Complex.conj_mul' (c z)
    rw [signatureUnitaryCentralCover_action_apply ρ hscalarρ z s x,
      signatureUnitaryCentralCover_action_apply ρ hscalarρ z s y, inner_smul_left, inner_smul_right,
      ← mul_assoc, hz, one_mul, h s]
  · exact fun h g x y => h g.val x y

variable [mU : MeasurableSpace ↥(signatureUnitary n r)] [BorelSpace ↥(signatureUnitary n r)]
variable [mS : MeasurableSpace ↥(signatureDetOne n r)] [BorelSpace ↥(signatureDetOne n r)]

include mU mS

/-- For a unitary scalar action, matrix coefficients have the same `L^p` condition
on the full group with the pushed-forward measure and on the determinant-one group. -/
theorem signatureDetOneRestrict_matrixCoefficient_memLp_iff {p : ℝ≥0∞}
    (hρ : IsContinuousRepresentation ρ)
    (ν : Measure Circle) [IsProbabilityMeasure ν] (μ : Measure S) [SFinite μ] (x y : E) :
    MemLp (fun g : U => ⟪x, ρ g y⟫_ℂ) p
        (Measure.map (signatureUnitaryCentralCover n r) (ν.prod μ)) ↔
      MemLp (fun g : S => ⟪x, signatureDetOneRestrict ρ g y⟫_ℂ) p μ := by
  refine signatureUnitaryCentralCover_memLp_iff r ν μ
    (continuous_const.inner (hρ.comp (continuous_id.prodMk continuous_const))) ?_
  intro z g
  change ‖⟪x, ρ (signatureUnitaryCentralCover n r (z, g)) y⟫_ℂ‖ = ‖⟪x, ρ g.val y⟫_ℂ‖
  rw [signatureUnitaryCentralCover_action_apply ρ hscalarρ, inner_smul_right, norm_mul, hc, one_mul]
  rfl

end InnerProduct

end Langlands.Shimura
