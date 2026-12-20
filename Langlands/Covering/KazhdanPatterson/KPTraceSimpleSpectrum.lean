import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Covering.KazhdanPatterson.KPTracePowerValues
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Simple nonzero spectrum from symmetric products of translates -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Langlands.Archimedean Module.End
open scoped Classical

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [NormedSpace ℂ H]
  {π : G →* (H →L[ℂ] H)} {T : H →L[ℂ] H}

/-- A symmetry satisfied by integration against bi-invariant kernels on a Gelfand pair. -/
def KPTraceSymmetricProducts (π : G →* (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∀ (g h : G) (x : H), T (π g (T (π h (T x)))) = T (π h (T (π g (T x))))

namespace KPTraceSymmetricProducts

private theorem image_le (hi : IsTopologicallyIrreducible π) (W : Submodule ℂ H)
    (hc : IsClosed (W : Set H)) {x : H} (hx : x ≠ 0) (h : ∀ g, T (π g x) ∈ W) :
    ∀ y, T y ∈ W := by
  let U := ⨅ g : G, W.comap (T.comp (π g)).toLinearMap
  have hm (v : H) : v ∈ U ↔ ∀ g, T (π g v) ∈ W := Submodule.mem_iInf _
  have hu : IsClosed (U : Set H) := by
    have he : (U : Set H) = ⋂ g : G, (T.comp (π g)) ⁻¹' (W : Set H) := by
      ext v
      rw [Set.mem_iInter]
      exact hm v
    rw [he]
    exact isClosed_iInter fun g => hc.preimage (T.comp (π g)).continuous
  have hinv (g : G) (v : H) (hv : v ∈ U) : π g v ∈ U := by
    apply (hm _).mpr
    intro k
    simpa only [map_mul, mul_apply_eq_comp] using (hm _).mp hv (k*g)
  have ht := (hi.2 U hu hinv).resolve_left fun he => hx (he.le ((hm _).mpr h))
  intro y
  simpa using (hm y).mp (ht.ge Submodule.mem_top) 1

variable {z : ℂ}
local notation "E" => eigenspace T.toLinearMap z

private theorem swap (hs : KPTraceSymmetricProducts π T) (hz : z ≠ 0) (g h : G)
    (v : H) (hv : v ∈ E) : T (π g (T (π h v))) = T (π h (T (π g v))) := by
  have he : T v = z • v := mem_eigenspace_iff.mp hv
  have hh := hs g h v
  simp only [he, map_smul] at hh
  exact smul_right_injective H hz hh

private theorem stable (hs : KPTraceSymmetricProducts π T) (hz : z ≠ 0) (g : G)
    (v : H) (hv : v ∈ E) : T (π g v) ∈ E := by
  have he : T v = z • v := mem_eigenspace_iff.mp hv
  apply mem_eigenspace_iff.mpr
  change T (T (π g v)) = z • T (π g v)
  simpa only [map_one, one_apply_eq_self, he, map_smul] using hs.swap hz 1 g v hv

private theorem scalar (hs : KPTraceSymmetricProducts π T) (hi : IsTopologicallyIrreducible π)
    (hz : z ≠ 0) (hd : 0 < Module.finrank ℂ E) (g : G) :
    ∃ a : ℂ, ∀ x ∈ E, T (π g x) = a • x := by
  let : Module.Finite ℂ E := Module.finite_of_finrank_pos hd
  have : Nontrivial E := Module.finrank_pos_iff.mp hd
  let B := T.comp (π g)
  let f : Module.End ℂ E := B.toLinearMap.restrict (hs.stable hz g)
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue f
  obtain ⟨x, hxe, hx⟩ := ha.exists_hasEigenvector
  have hx' : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  have he : T (π g x.val) = a • x.val := congrArg Subtype.val (mem_eigenspace_iff.mp hxe)
  let W := eigenspace B.toLinearMap a
  have hc : IsClosed (W : Set H) := by
    have heq : (W : Set H) = {v : H | B v = a • v} := Set.ext fun _ => mem_eigenspace_iff
    rw [heq]
    exact isClosed_eq B.continuous (continuous_const.smul continuous_id)
  have h (k : G) : T (π k x.val) ∈ W := by
    apply mem_eigenspace_iff.mpr
    change T (π g (T (π k x.val))) = _
    rw [hs.swap hz g k _ x.property, he, map_smul, map_smul]
  refine ⟨a, fun v hv => ?_⟩
  have hh := image_le hi W hc hx' h (z⁻¹ • v)
  rw [map_smul, show T v = z • v from mem_eigenspace_iff.mp hv, inv_smul_smul₀ hz] at hh
  exact mem_eigenspace_iff.mp hh

/-- Nonzero eigenspaces of positive finite dimension have dimension one. -/
def SimpleSpectrumStatement (π : G →* (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  KPTraceSymmetricProducts π T → IsTopologicallyIrreducible π → ∀ z : ℂ, z ≠ 0 →
    0 < Module.finrank ℂ (eigenspace T.toLinearMap z) → Module.finrank ℂ (eigenspace T.toLinearMap z) = 1

theorem simpleSpectrum : SimpleSpectrumStatement π T := by
  intro hs hi z hz hd
  have : Module.Finite ℂ (eigenspace T.toLinearMap z) := Module.finite_of_finrank_pos hd
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hd
  have hx' : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  let W := Submodule.span ℂ {x.val}
  have h (g : G) : T (π g x.val) ∈ W := by
    obtain ⟨a,ha⟩ := hs.scalar hi hz hd g
    exact Submodule.mem_span_singleton.mpr ⟨a,(ha _ x.property).symm⟩
  apply (finrank_eq_one_iff_of_nonzero' x hx).mpr
  intro v
  have hh := image_le hi W W.closed_of_finiteDimensional hx' h (z⁻¹ • v.val)
  rw [map_smul, show T v.val = z • v.val from mem_eigenspace_iff.mp v.property, inv_smul_smul₀ hz] at hh
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hh
  exact ⟨a,Subtype.ext ha⟩

end KPTraceSymmetricProducts
end Langlands.KazhdanPatterson
