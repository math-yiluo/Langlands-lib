import Langlands.Representation.RealReductive.UnitaryLieUniformDerivativeBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Boundary jets of weighted Lie orbital integrals

For Haar measure and a smooth compactly supported ambient test, the
regular angular jets have limits at the boundary of each ordered chamber.
The derivative of the next order bounds their Lipschitz constants on
bounded convex subsets, so completeness gives the boundary limits.
-/

open Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped Classical ContDiff Matrix.Norms.Operator NNReal

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Orderings" => ι → Equiv.Perm (Fin n)

omit [Fintype ι] in
/-- An ordered chamber consists of vectors with distinct entries within each factor. -/
theorem unitaryLieAngleChamber_subset_regular (w : Orderings) :
    unitaryLieAngleChamber w ⊆ unitaryLieRegularAngles := by
  intro θ hθ i a b hab
  have h : θ (i, w i ((w i).symm a)) = θ (i, w i ((w i).symm b)) := by simpa using hab
  exact (w i).symm.injective ((hθ i).injective h)

omit [Fintype ι] in
/-- The ordered chambers cover the regular angular locus. -/
theorem unitaryLieRegularAngles_eq_iUnion_chambers :
    unitaryLieRegularAngles (ι := ι) (n := n) = ⋃ w : Orderings, unitaryLieAngleChamber w := by
  ext θ
  rw [mem_iUnion]
  constructor
  · intro hθ
    let w (i : ι) := Tuple.sort fun a : Fin n => θ (i, a)
    exact ⟨w, fun i => (Tuple.monotone_sort _).strictMono_of_injective
      ((hθ i).comp (w i).injective)⟩
  · rintro ⟨w, hw⟩
    exact unitaryLieAngleChamber_subset_regular w hw

omit [Fintype ι] in
/-- Ordered chambers are intersections of open linear half spaces. -/
theorem convex_unitaryLieAngleChamber (w : Orderings) : Convex ℝ (unitaryLieAngleChamber w) := by
  have he : unitaryLieAngleChamber w = ⋂ (i : ι) (a : Fin n) (b : Fin n) (_ : a < b),
      {θ : Angles | θ (i, w i a) - θ (i, w i b) < 0} := by
    ext θ
    simp only [unitaryLieAngleChamber, StrictMono, Set.mem_ofPred_eq, mem_iInter, sub_neg]
  rw [he]
  refine convex_iInter fun i => convex_iInter fun a => convex_iInter fun b => convex_iInter fun _ => ?_
  let L : Angles →ₗ[ℝ] ℝ :=
    (LinearMap.proj (i, w i a) : Angles →ₗ[ℝ] ℝ) - LinearMap.proj (i, w i b)
  exact convex_halfSpace_lt L.isLinear 0

omit [Fintype ι] in
/-- The origin belongs to the closure of every ordered chamber. -/
theorem zero_mem_closure_unitaryLieAngleChamber (w : Orderings) :
    (0 : Angles) ∈ closure (unitaryLieAngleChamber w) := by
  let v : Angles := fun q => ((w q.1).symm q.2 : ℕ)
  have hv : ∀ t : ℝ, 0 < t → t • v ∈ unitaryLieAngleChamber w := by
    intro t ht i a b hab
    have hin : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr hab
    change t * v (i, w i a) < t * v (i, w i b)
    simpa [v] using mul_lt_mul_of_pos_left hin ht
  have hcont : Continuous ((id : ℝ → ℝ) • fun _ => v) :=
    continuous_id.smul continuous_const
  have h0 : Tendsto (fun t : ℝ => t • v) (𝓝 (0 : ℝ)) (𝓝 (0 : Angles)) := by
    have ht := hcont.tendsto (0 : ℝ)
    change Tendsto (fun t : ℝ => t • v) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • v)) at ht
    simpa only [zero_smul] using ht
  have htend : Tendsto (fun t : ℝ => t • v) (𝓝[>] (0 : ℝ)) (𝓝[unitaryLieAngleChamber w] (0 : Angles)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t ht => hv t ht⟩
  exact mem_closure_iff_nhdsWithin_neBot.mpr htend.neBot

/-- The chamber limit of the order `k` jet at a point in the chamber closure. -/
def unitaryLieChamberJet (μ : Measure G) (F : A → ℂ) (w : Orderings) (k : ℕ) (x : Angles) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Angles) ℂ :=
  limUnder (𝓝[unitaryLieAngleChamber w] x)
    (fun θ => iteratedFDeriv ℝ k (unitaryWeightedLieOrbital μ F) θ)

/-- The orbital jet tends to its chamber value at every point of the closure. -/
theorem tendsto_unitaryLieChamberJet (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) (w : Orderings) (k : ℕ) {x : Angles}
    (hx : x ∈ closure (unitaryLieAngleChamber w)) :
    Tendsto (fun θ => iteratedFDeriv ℝ k (unitaryWeightedLieOrbital μ F) θ)
      (𝓝[unitaryLieAngleChamber w] x) (𝓝 (unitaryLieChamberJet μ F w k x)) := by
  let r := ‖x‖ + 1
  let s := unitaryLieAngleChamber w ∩ Metric.closedBall (0 : Angles) r
  let f := iteratedFDeriv ℝ k (unitaryWeightedLieOrbital μ F)
  obtain ⟨B, hB, hbound⟩ := exists_iteratedFDeriv_bound_unitaryWeightedLieOrbital μ hF hS
    (r := r) (by dsimp [r]; positivity) (k + 1)
  let C : ℝ≥0 := ⟨B, hB⟩
  have hL : LipschitzOnWith C f s := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) _ _
      ((convex_unitaryLieAngleChamber w).inter (convex_closedBall _ _))
    · intro θ hθ
      have h := contDiffAt_unitaryWeightedLieOrbital μ hF hS
        (unitaryLieAngleChamber_subset_regular w hθ.1)
      exact (h.iteratedFDeriv_right (m := (1 : ℕ∞ω)) (i := k) (by simp)).differentiableAt_one
    · intro θ hθ
      change ‖fderiv ℝ f θ‖ ≤ B
      exact (norm_fderiv_iteratedFDeriv (n := k)).trans_le
        (hbound θ (unitaryLieAngleChamber_subset_regular w hθ.1) (by simpa using hθ.2))
  have hxball : x ∈ Metric.ball (0 : Angles) r := by simp [r]
  have hnb : Metric.closedBall (0 : Angles) r ∈ 𝓝 x :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hxball) Metric.ball_subset_closedBall
  have hs : 𝓝[unitaryLieAngleChamber w] x ≤ 𝓟 s :=
    le_principal_iff.mpr (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds hnb))
  have : NeBot (𝓝[unitaryLieAngleChamber w] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hL.uniformContinuousOn hs).le_nhds_lim

/-- The full collision derivative has a finite limit through each ordered chamber. -/
theorem exists_tendsto_unitaryLieCollisionDerivative_chamber (μ : Measure G) [IsHaarMeasure μ]
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) (w : Orderings) :
    ∃ c : ℂ, Tendsto (collisionDerivative ι n 0 (unitaryWeightedLieOrbital μ F))
      (𝓝[unitaryLieAngleChamber w] (0 : Angles)) (𝓝 c) := by
  let k := (collisionRoots ι n (0 : Angles)).card
  let v (j : Fin k) := rootDirection ι n ((collisionRoots ι n (0 : Angles)).equivFin.symm j)
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Angles) ℂ v
  exact ⟨ev (unitaryLieChamberJet μ F w k 0), (ev.continuous.tendsto _).comp
    (tendsto_unitaryLieChamberJet μ hF hS w k (zero_mem_closure_unitaryLieAngleChamber w))⟩

/-- A common limit over the ordered chambers gives the same limit over the
regular angular locus. -/
theorem tendsto_unitaryLieRegularAngles_of_chambers {Y : Type*} [TopologicalSpace Y]
    {f : Angles → Y} {x : Angles} {y : Y}
    (h : ∀ w : Orderings, Tendsto f (𝓝[unitaryLieAngleChamber w] x) (𝓝 y)) :
    Tendsto f (𝓝[unitaryLieRegularAngles] x) (𝓝 y) := by
  simpa only [unitaryLieRegularAngles_eq_iUnion_chambers, nhdsWithin_iUnion, tendsto_iSup] using h

end

end Langlands.RealReductive
