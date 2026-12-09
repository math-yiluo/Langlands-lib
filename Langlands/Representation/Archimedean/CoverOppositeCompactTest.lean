import Langlands.Representation.Archimedean.CoverCompactProductCoordinates
import Langlands.Representation.Archimedean.CoverOppositeCoordinates
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.ContinuousMap.Compact

/-!
# First derivative control for compact tests on the lifted opposite chart

A finite sum of first compact derivative norms controls the local difference
from the identity value. The directions and constants depend on the chart.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped BigOperators ContDiff Manifold Topology

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] (p : E →* G)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "K" => R.coverMaximalCompact p
local notation "γ" => R.compactOneParameter p

private theorem hasDerivAt_coverCompactRightDerivative (v : K → V)
    (hv : IsSmoothAlong γ v) (X : R.realKAlgebra) (k : K) :
    HasDerivAt (fun t : ℝ => v (k * γ X (Multiplicative.ofAdd t)))
      (rightDerivative (γ X) v k) 0 := by
  obtain ⟨D, hD₀, _, hd⟩ := hv
  have h : HasDerivAt (fun t : ℝ => v (k * γ X (Multiplicative.ofAdd t))) (D [X] k) 0 := by
    simpa only [hD₀] using hd X [] k
  rw [rightDerivative, h.deriv]
  exact h

/-- The first compact Lie derivative of a section smooth along the lifted
compact one-parameter subgroups, as a continuous map. -/
def RealReductiveGroup.coverCompactRightDerivative (v : K → V)
    (hv : IsSmoothAlong γ v) (X : R.realKAlgebra) : C(K, V) :=
  ⟨rightDerivative (γ X) v, by
    obtain ⟨D, hD₀, hc, hd⟩ := hv
    have h : rightDerivative (γ X) v = D [X] := by
      funext k
      simpa only [rightDerivative, hD₀] using (hd X [] k).deriv
    exact h.symm ▸ hc [X]⟩

section Compact

variable [CompactSpace (R.coverMaximalCompact p)]

private theorem norm_sub_coverCompactOneParameter_le (v : K → V)
    (hv : IsSmoothAlong γ v) (X : R.realKAlgebra) (k : K) (t : ℝ) :
    ‖v (k * γ X (Multiplicative.ofAdd t)) - v k‖ ≤
      ‖R.coverCompactRightDerivative p v hv X‖ * ‖t‖ := by
  let f (s : ℝ) := v (k * γ X (Multiplicative.ofAdd s))
  have hf (s : ℝ) : HasDerivAt f (rightDerivative (γ X) v
      (k * γ X (Multiplicative.ofAdd s))) s := by
    have h := hasDerivAt_coverCompactRightDerivative R p v hv X (k * γ X (Multiplicative.ofAdd s))
    have hcomp := h.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
    simpa only [Function.comp_def, f, one_smul, id_eq, mul_assoc, ← map_mul, ← ofAdd_add,
      ← add_sub_assoc, add_sub_cancel_left] using hcomp
  have hb (s : ℝ) : ‖deriv f s‖ ≤ ‖R.coverCompactRightDerivative p v hv X‖ := by
    rw [(hf s).deriv]
    exact (R.coverCompactRightDerivative p v hv X).norm_coe_le_norm _
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hf s).differentiableAt) (fun s _ => hb s)
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  simpa only [f, ofAdd_zero, map_one, mul_one, sub_zero] using h

/-- The change of a compact section along a product of one-parameter
subgroups is bounded by the sum of the derivative norms times the supremum
norm of the product coordinates. -/
theorem RealReductiveGroup.norm_sub_coverCompactOneParameterProduct_le (v : K → V)
    (hv : IsSmoothAlong γ v) {d : ℕ} (X : Fin d → R.realKAlgebra)
    (k : K) (t : Fin d → ℝ) :
    ‖v (k * R.coverCompactOneParameterProduct p X t) - v k‖ ≤
      (∑ i, ‖R.coverCompactRightDerivative p v hv (X i)‖) * ‖t‖ := by
  let a (i : Fin d) := ‖R.coverCompactRightDerivative p v hv (X i)‖
  let b (i : Fin d) := γ (X i) (Multiplicative.ofAdd (t i))
  have hb (l : List (Fin d)) (k : K) :
      ‖v (k * (l.map b).prod) - v k‖ ≤ (l.map a).sum * ‖t‖ := by
    induction l generalizing k with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ← mul_assoc, add_mul]
      calc
        _ ≤ ‖v ((k * b i) * (l.map b).prod) - v (k * b i)‖ + ‖v (k * b i) - v k‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (l.map a).sum * ‖t‖ + a i * ‖t‖ :=
          add_le_add (ih (k * b i)) ((norm_sub_coverCompactOneParameter_le R p v hv (X i) k (t i)).trans
            (mul_le_mul_of_nonneg_left (norm_le_pi_norm t i) (norm_nonneg _)))
        _ = _ := add_comm _ _
  simpa only [List.finRange, List.map_ofFn, Function.comp_def, List.sum_ofFn, a, b,
    RealReductiveGroup.coverCompactOneParameterProduct] using hb (List.finRange d) k

end Compact

variable {R} [IsTopologicalGroup E] (P : ParabolicPair R)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "n" => fun Y : W => R.coverExp p (Y : R.lieAlgebra)
local notation "c" => fun Y : W => P.coverCompactCoordinate p hp hP (n Y)

/-- The local compact-section difference on the lifted opposite chart is
bounded by the norm of the opposite coordinate times a fixed sum of first
compact derivative norms. -/
theorem ParabolicPair.exists_norm_coverCompactSection_opposite_sub_le :
    letI : CompactSpace K :=
      isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
    ∃ (d : ℕ) (X : Fin d → R.realKAlgebra) (r : ℝ), 0 < r ∧ ∃ C ≥ (0 : ℝ),
      ∀ (v : K → V) (hv : IsSmoothAlong γ v) (Y : W), ‖Y‖ ≤ r →
        ‖v (c Y) - v 1‖ ≤ (C * ∑ i, ‖R.coverCompactRightDerivative p v hv (X i)‖) * ‖Y‖ := by
  let := R.expChartedSpace
  let := R.rangeChartedSpace
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  obtain ⟨d, X, hX⟩ := P.exists_coverCompactCoordinate_localProduct p hp hP
  obtain ⟨q, hq, hq₀, hproduct⟩ := hX 1
  let u := fun Y : W => q (R.exp (Y : R.lieAlgebra))
  have hu₀ : u 0 = 0 := by simpa only [u, Submodule.coe_zero, R.exp_zero, map_one] using hq₀
  have hexp : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ R.exp :=
    (R.contMDiff_rangeEquiv_and_symm ∞).2.comp R.isExpLieAlgebra.contMDiff_expG
  have hcurve : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, R.lieAlgebra) ∞
      (fun Y : W => R.exp (Y : R.lieAlgebra)) :=
    hexp.comp P.oppositePair.nilradicalLieSpace.subtypeL.contDiff.contMDiff
  have hu : ContDiffAt ℝ ∞ u 0 :=
    (hq.comp_of_eq hcurve.contMDiffAt (by simp only [Submodule.coe_zero, R.exp_zero, map_one])).contDiffAt
  obtain ⟨C, U, hU, hLip⟩ := (hu.of_le (by exact_mod_cast le_top)).exists_lipschitzOnWith
  have hn : Tendsto n (𝓝 (0 : W)) (𝓝 (1 : E)) := by
    have h := ((R.continuous_coverExp p hp).comp continuous_subtype_val).tendsto (0 : W)
    simpa only [Function.comp_def, Submodule.coe_zero, R.coverExp_zero p hp] using h
  have hprod : ∀ᶠ Y in 𝓝 (0 : W), c Y = R.coverCompactOneParameterProduct p X (u Y) := by
    filter_upwards [hn.eventually hproduct] with Y hY
    have hκ₁ : P.coverCompactCoordinate p hp hP (1 : E) = 1 :=
      P.coverCompactCoordinate_compact p hp hP 1
    simpa only [hκ₁, R.project_coverExp p hp, one_mul, u] using hY
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hU (show {Y : W | c Y = R.coverCompactOneParameterProduct p X (u Y)} ∈ 𝓝 0 from hprod))
  refine ⟨d, X, ε / 2, by positivity, C, C.coe_nonneg, fun v hv Y hY => ?_⟩
  have hY' : Y ∈ Metric.ball (0 : W) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  obtain ⟨hYU, hYprod⟩ := hball hY'
  have hcoord : ‖u Y‖ ≤ C * ‖Y‖ := by
    simpa only [hu₀, dist_zero_right] using hLip.dist_le_mul Y hYU 0 (mem_of_mem_nhds hU)
  rw [show c Y = R.coverCompactOneParameterProduct p X (u Y) from hYprod]
  simpa only [one_mul, mul_assoc, mul_left_comm] using
    (R.norm_sub_coverCompactOneParameterProduct_le p v hv X 1 (u Y)).trans
      (mul_le_mul_of_nonneg_left hcoord (Finset.sum_nonneg fun _ _ => norm_nonneg _))

end Langlands.RealReductive
