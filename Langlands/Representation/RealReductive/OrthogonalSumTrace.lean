import Langlands.Analysis.HilbertSumTraceProof
import Langlands.Analysis.OperatorTraceIsometry
import Langlands.Representation.RealReductive.IntegratedOperator

/-! # Traces over a finite orthogonal sum of subrepresentations

Let `π` be a Hilbert representation of `G` and let `e i : σ_i → π`, for `i` in `Fin n`, be
intertwining linear isometries with pairwise orthogonal ranges spanning `π`. If the integrated
operator `π(f) = ∫_H f(h) π(h) dμ(h)` on a subgroup `H` is trace class with trace `c`, then each
integrated operator `σ_i(f)` is trace class, and their traces add up to `c`
(`hasTraceOn_orthogonalSum`).
-/

noncomputable section

open Langlands.Analysis.OperatorIdeals MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Traces over a finite orthogonal sum.** For intertwining linear isometries
`e i : σ_i → π` with pairwise orthogonal ranges whose sum is the whole space, a trace `c` of
`π(f)` on a subgroup `H` splits as a sum of traces of the `σ_i(f)`. -/
theorem hasTraceOn_orthogonalSum (π : HilbertRepresentation G) {n : ℕ}
    (σ : Fin n → HilbertRepresentation G) (e : ∀ i, (σ i).Space →ₗᵢ[ℂ] π.Space)
    (he : ∀ i g x, e i ((σ i).action g x) = π.action g (e i x))
    (horth : ∀ i j, i ≠ j → ∀ (x : (σ i).Space) (y : (σ j).Space), ⟪e i x, e j y⟫_ℂ = 0)
    (htop : (⨆ i, LinearMap.range (e i).toLinearMap) = ⊤)
    (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ) {c : ℂ}
    (hc : HasTraceOn π.action H μ f c) :
    ∃ t : Fin n → ℂ, (∀ i, HasTraceOn (σ i).action H μ f (t i)) ∧ ∑ i, t i = c := by
  classical
  obtain ⟨T, hT, rfl, hTint⟩ := hc
  let W : Fin n → Submodule ℂ π.Space := fun i => LinearMap.range (e i).toLinearMap
  let ε : ∀ i, (σ i).Space ≃ₗᵢ[ℂ] W i := fun i => LinearIsometry.equivRange (e i)
  have hWc : ∀ i, CompleteSpace (W i) := fun i => (ε i).symm.toIsometryEquiv.completeSpace
  have hsum : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ) := by
    refine IsHilbertSum.mkInternal _ ?_ ?_
    · intro i j hij v w
      obtain ⟨x, hx⟩ := v.2
      obtain ⟨y, hy⟩ := w.2
      change ⟪(v : π.Space), (w : π.Space)⟫_ℂ = 0
      rw [← hx, ← hy]
      exact horth i j hij x y
    · change ⊤ ≤ (⨆ i, LinearMap.range (e i).toLinearMap).topologicalClosure
      rw [htop]
      exact Submodule.le_topologicalClosure _
  obtain ⟨htc, -, hhas, -⟩ := (hilbertSumTrace.{_, 0}).2 π.Space (Fin n) W hsum T hT
  let C : ∀ i, W i →L[ℂ] W i := fun i =>
    (W i).orthogonalProjectionOnto ∘L T ∘L (W i).subtypeL
  refine ⟨fun i => operatorTrace (C i), fun i => ?_, ?_⟩
  · let L : π.Space →L[ℂ] (σ i).Space :=
      ((ε i).symm.toContinuousLinearEquiv : W i →L[ℂ] (σ i).Space) ∘L
        (W i).orthogonalProjectionOnto
    have hL : ∀ y : (σ i).Space, L (e i y) = y := by
      intro y
      have h1 : (e i y : π.Space) = ((ε i y : W i) : π.Space) := rfl
      simp only [L, ContinuousLinearMap.comp_apply, h1,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      simp
    have hact : ∀ (h : H) (x : (σ i).Space),
        f (h : G) • (σ i).action (h : G) x = L (f (h : G) • π.action (h : G) (e i x)) := by
      intro h x
      rw [map_smul, ← he, hL]
    refine ⟨isometryConj (ε i).symm (C i), isTraceClass_isometryConj _ _ (htc i),
      operatorTrace_isometryConj _ _ (htc i), fun x => ?_⟩
    have hint := hTint (e i x)
    simp_rw [hact]
    refine ⟨L.integrable_comp hint.1, ?_⟩
    rw [L.integral_comp_comm hint.1, ← hint.2]
    have h1 : (e i x : π.Space) = ((ε i x : W i) : π.Space) := rfl
    simp [isometryConj, C, L, h1]
  · exact (hasSum_fintype _).unique hhas

end Langlands.RealReductive
