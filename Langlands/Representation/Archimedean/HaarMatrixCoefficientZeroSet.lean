import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Haar measure of a finite-dimensional coefficient's zero set -/

noncomputable section

open Filter MeasureTheory Set
open scoped Pointwise Topology

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The linear span of the values of an orbit map on a subset of the group. -/
def representationOrbitSpan (ρ : Representation ℝ G V) (v : V) (S : Set G) : Submodule ℝ V :=
  Submodule.span ℝ ((fun g => ρ g v) '' S)

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ V]

/-- A continuous coefficient of a finite-dimensional representation vanishes on an entire
connected component if its zero set in that component has positive Haar measure. -/
theorem matrixCoefficient_eq_zero_on_connectedComponent_of_pos
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegular] (ρ : Representation ℝ G V)
    (v : V) (ℓ : V →ₗ[ℝ] ℝ) (a : G) (hc : Continuous (fun g => ℓ (ρ g v)))
    (hpos : 0 < μ {g | g ∈ connectedComponent a ∧ ℓ (ρ g v) = 0}) :
    ∀ x ∈ connectedComponent a, ℓ (ρ x v) = 0 := by
  classical
  let S : Set G := {g | g ∈ connectedComponent a ∧ ℓ (ρ g v) = 0}
  have hS : MeasurableSet S :=
    (isClosed_connectedComponent.inter (isClosed_eq hc continuous_const)).measurableSet
  obtain ⟨K₀, hK₀S, hK₀, hK₀pos⟩ := hS.exists_lt_isCompact hpos
  have hex : ∃ n, ∃ K : Set G, K ⊆ S ∧ IsCompact K ∧ 0 < μ K ∧
      Module.finrank ℝ (representationOrbitSpan ρ v K) = n :=
    ⟨_, K₀, hK₀S, hK₀, hK₀pos, rfl⟩
  obtain ⟨K, hKS, hK, hKpos, hdim⟩ := Nat.find_spec hex
  let W := representationOrbitSpan ρ v K
  have hker : W ≤ LinearMap.ker ℓ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    exact (hKS hg).2
  let A : Subgroup G :=
    { carrier := {g | W.map (ρ g) = W}
      one_mem' := by simp [Module.End.one_eq_id, Submodule.map_id]
      mul_mem' := by
        intro g h hg hh
        change W.map (ρ g) = W at hg
        change W.map (ρ h) = W at hh
        change W.map (ρ (g * h)) = W
        rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp, hh, hg]
      inv_mem' := by
        intro g hg
        change W.map (ρ g) = W at hg
        change W.map (ρ g⁻¹) = W
        calc
          _ = (W.map (ρ g)).map (ρ g⁻¹) := by rw [hg]
          _ = W := by
            rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel,
              map_one, Module.End.one_eq_id, Submodule.map_id] }
  have hA : (A : Set G) ∈ 𝓝 1 := by
    filter_upwards [eventually_nhds_one_measure_smul_sdiff_lt hK hK.isClosed hKpos.ne' (μ := μ)]
      with g hg
    let L := g • K ∩ K
    have hL : IsCompact L := (hK.smul g).inter_right hK.isClosed
    have hLpos : 0 < μ L := by
      by_contra! h
      have hzero : μ (g • K ∩ K) = 0 := le_bot_iff.mp h
      rw [measure_sdiff_null' hzero, measure_smul] at hg
      exact (lt_irrefl _ hg)
    let W' := representationOrbitSpan ρ v L
    have hW' : W' ≤ W := Submodule.span_mono (image_mono inter_subset_right)
    have hdim' : Module.finrank ℝ W ≤ Module.finrank ℝ W' :=
      hdim.trans_le (Nat.find_min' hex ⟨L, inter_subset_right.trans hKS, hL, hLpos, rfl⟩)
    have hWW' : W' = W := Submodule.eq_of_le_of_finrank_le hW' hdim'
    have hmap : W' ≤ W.map (ρ g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, hk, rfl⟩ := hx.1
      refine ⟨ρ k v, Submodule.subset_span ⟨k, hk, rfl⟩, ?_⟩
      change ρ g (ρ k v) = ρ (g * k) v
      rw [map_mul, Module.End.mul_apply]
    have hm : W ≤ W.map (ρ g) := hWW' ▸ hmap
    exact (Submodule.eq_of_le_of_finrank_le hm (Submodule.finrank_map_le _ _)).symm
  have hopen : IsOpen (A : Set G) := A.isOpen_of_mem_nhds hA
  have hclopen : IsClopen (A : Set G) := ⟨A.isClosed_of_isOpen hopen, hopen⟩
  have hconnected : connectedComponent (1 : G) ⊆ A :=
    hclopen.connectedComponent_subset A.one_mem
  have hKne : K.Nonempty := nonempty_of_measure_ne_zero hKpos.ne'
  obtain ⟨k, hk⟩ := hKne
  intro x hx
  have hxk : x ∈ connectedComponent k := by
    rwa [← connectedComponent_eq (hKS hk).1]
  have hxk' : x * k⁻¹ ∈ connectedComponent (1 : G) := by
    have h := (Homeomorph.mulRight k⁻¹).continuous.image_connectedComponent_subset k
      ⟨x, hxk, rfl⟩
    simpa using h
  have hstab : W.map (ρ (x * k⁻¹)) = W := hconnected hxk'
  have hv : ρ k v ∈ W := Submodule.subset_span ⟨k, hk, rfl⟩
  have hxv : ρ x v ∈ W := by
    rw [← hstab]
    exact ⟨ρ k v, hv, by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]⟩
  exact hker hxv

/-- On any connected component where a continuous finite-dimensional coefficient takes a
nonzero value, its zero locus has Haar measure zero. -/
theorem measure_zero_matrixCoefficient_on_connectedComponent
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegular] (ρ : Representation ℝ G V)
    (v : V) (ℓ : V →ₗ[ℝ] ℝ) {a b : G} (hc : Continuous (fun g => ℓ (ρ g v)))
    (hb : b ∈ connectedComponent a) (hnz : ℓ (ρ b v) ≠ 0) :
    μ {g | g ∈ connectedComponent a ∧ ℓ (ρ g v) = 0} = 0 :=
  not_ne_iff.mp fun h => hnz
    (matrixCoefficient_eq_zero_on_connectedComponent_of_pos μ ρ v ℓ a hc
      (pos_iff_ne_zero.mpr h) b hb)

end Langlands.Archimedean
