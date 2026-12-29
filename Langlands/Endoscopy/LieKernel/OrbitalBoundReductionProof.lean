import Langlands.Endoscopy.LieKernel.OrbitalBoundReduction
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof

/-! # Harish-Chandra's bound on one Cartan from local boundedness: the proof -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

namespace OrbitalBoundReduction

/-- A real function bounded near each point of a compact set, on the points satisfying `p`,
is bounded on all points of the compact set satisfying `p`. -/
theorem exists_bound_of_locallyBounded {E : Type*} [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) (p : E → Prop) (g : E → ℝ)
    (h : ∀ z ∈ K, ∃ U ∈ 𝓝 z, ∃ c : ℝ, ∀ y ∈ U, p y → g y ≤ c) :
    ∃ c : ℝ, ∀ y ∈ K, p y → g y ≤ c := by
  classical
  choose U hU c hc using h
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hU
  refine ⟨∑ z ∈ t, max 0 (c z.1 z.2), fun y hy hpy => ?_⟩
  obtain ⟨z, hz, hyU⟩ := Set.mem_iUnion₂.mp (ht hy)
  exact (hc z.1 z.2 y hyU hpy).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (f := fun z : K => max 0 (c z.1 z.2))
      (fun _ _ => le_max_left _ _) hz))

end OrbitalBoundReduction

open OrbitalBoundReduction in
/-- Harish-Chandra's bound on one Cartan follows from the properness of the conjugation map
on the Cartan and the local boundedness of the normalized orbital integrals there. -/
theorem orbitalBoundReduction : OrbitalBoundReductionStatement.{u} := by
  intro hProper hLocal F _ _ _ _ _ G _ _ hG ψ P hP f x hx
  have hK : IsCompact (tsupport (f : Space G → ℂ)) := f.hasCompactSupport
  obtain ⟨C, hC, hCK⟩ := hProper G hG x hx _ hK
  have hC' : IsCompact (((↑) : Cartan G x → Space G) '' C) :=
    hC.image continuous_subtype_val
  obtain ⟨c, hc⟩ := exists_bound_of_locallyBounded hC'
    (fun y => Regular G y ∧ torus G y = torus G x) (fun y => ‖P.J y f‖) (by
      rintro _ ⟨v, -, rfl⟩
      obtain ⟨U, hU, c, hc⟩ := hLocal G hG ψ P hP f x hx v.1 v.2
      exact ⟨U, hU, c, fun y hy hpy => hc y hy hpy.1 hpy.2⟩)
  refine ⟨max 1 c, lt_max_of_lt_left one_pos, fun y hy hyx => ?_⟩
  by_cases hJ : P.J y f = 0
  · rw [hJ, norm_zero]
    exact (zero_lt_one.trans_le (le_max_left _ _)).le
  · have hyC : y ∈ Cartan G x :=
      OrbitMeasuresProof.cartan_le hy hyx.le (OrbitMeasuresProof.mem_cartan.mpr (lie_self y))
    obtain ⟨g, hg⟩ : ∃ g : rationalPoints G, (f : Space G → ℂ) (g⁻¹ • y) ≠ 0 := by
      by_contra hne
      push Not at hne
      apply hJ
      have h0 : ActionOrbital.orbitFunction (rationalPoints G) y (f : Space G → ℂ) = 0 := by
        funext q
        induction q using Quotient.inductionOn with
        | h g => exact hne g
      simp [Kernel.J, hy, ActionOrbital.orbitalIntegral, h0]
    have hmem : (⟨y, hyC⟩ : Cartan G x) ∈ C := hCK ⟨y, hyC⟩ g⁻¹ (subset_tsupport _ hg)
    exact (hc y ⟨⟨y, hyC⟩, hmem, rfl⟩ ⟨hy, hyx⟩).trans (le_max_right _ _)

end Langlands.Endoscopy.LieKernel
