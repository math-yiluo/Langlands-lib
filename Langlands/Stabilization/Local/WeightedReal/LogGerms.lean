import Langlands.LinearAlgebra.GMFamilies
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Real logarithmic germs for weighted approximation -/

noncomputable section

open Classical Filter Asymptotics Langlands.GMFamily
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E) (a : Submodule ℝ E)

/-- The nonzero `α_L` on the Levi space `a`, over all larger Levis. -/
def projectedForms : Finset (StrongDual ℝ a) :=
  ((leviSpaces R a).biUnion fun b =>
    (restrictedRoots a R).image fun α => paramProj a b (innerSL ℝ α)).erase 0

/-- The open complement of the projected root hyperplanes. -/
def regular : Set a := {H | ∀ α ∈ projectedForms R a, α H ≠ 0}

/-- The angular inequalities defining an adequate domain after restriction to
an open neighborhood of zero. -/
def cone (c : ℝ) : Set a := {H | ∀ α ∈ projectedForms R a, c * ‖H‖ < |α H|}

/-- Approach zero through the adequate domains with fixed angular constant `c`. -/
def approach (c : ℝ) : Filter (regular R a) :=
  Filter.comap Subtype.val (𝓝[cone R a c] (0 : a))

/-- One logarithmic factor of MW V.6.1 with a nonzero real scale. -/
def factor (α : projectedForms R a) (r : {x : ℝ // x ≠ 0}) (H : regular R a) : ℂ :=
  let x := r.val * α.val H.val
  (Real.log |Real.exp x - Real.exp (-x)| : ℝ)

/-- Finite complex linear combinations of products of logarithmic factors,
including the empty product. -/
def logFunctions : Subalgebra ℂ (regular R a → ℂ) :=
  Algebra.adjoin ℂ {v | ∃ α r, v = factor R a α r}

/-- A single positive exponent works for all angular constants. The bounding
constant and size of the neighborhood may depend on the angular constant. -/
def WeaklyZero (u : regular R a → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ c : ℝ, 0 < c → u =O[approach R a c] fun H => ‖H.val‖ ^ r

/-- Weak equivalence of representatives near zero. -/
def WeaklyEquivalent (u v : regular R a → ℂ) : Prop := WeaklyZero R a (u - v)

private theorem weaken_exponent {r s : ℝ} (hs : 0 < s) (hr : s ≤ r) (c : ℝ) :
    (fun H : regular R a => ‖H.val‖ ^ r) =O[approach R a c] fun H => ‖H.val‖ ^ s := by
  have ht : Tendsto (fun H : regular R a => H.val) (approach R a c) (𝓝 (0 : a)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  apply IsBigO.of_bound 1
  filter_upwards [ht (Metric.ball_mem_nhds (0 : a) one_pos)] with H hH
  have h : ‖H.val‖ ≤ 1 := le_of_lt (by simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hH)
  simp only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h hs.le hr

/-- The subspace of logarithmic functions weakly equivalent to zero. -/
def weakKernel : Submodule ℂ (logFunctions R a) where
  carrier := {u | WeaklyZero R a u.val}
  zero_mem' := ⟨1, one_pos, fun _ _ => isBigO_zero _ _⟩
  add_mem' := by
    rintro u v ⟨r, hr, hu⟩ ⟨s, hs, hv⟩
    have hp := lt_min hr hs
    refine ⟨min r s, hp, fun c hc => ?_⟩
    exact ((hu c hc).trans (weaken_exponent R a hp (min_le_left _ _) c)).add
      ((hv c hc).trans (weaken_exponent R a hp (min_le_right _ _) c))
  smul_mem' := by
    rintro z u ⟨r, hr, hu⟩
    exact ⟨r, hr, fun c hc => (hu c hc).const_smul_left z⟩

/-- MW's quotient space of logarithmic germs. -/
abbrev GermSpace := logFunctions R a ⧸ weakKernel R a

/-- Multiplication by a logarithmic function preserves weak vanishing. -/
def LogProductStatement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) : Prop :=
  ∀ (u : regular R a → ℂ) (v : logFunctions R a),
    WeaklyZero R a u → WeaklyZero R a (u * v.val)

end Langlands.Stabilization.Local.WeightedReal.LogGerms
