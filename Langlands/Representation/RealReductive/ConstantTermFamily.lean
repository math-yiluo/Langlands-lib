import Langlands.Representation.RealReductive.ConstantTermContinuityStatement

/-!
# The constant term as a smooth family of Schwartz functions on the Levi group

For a parabolic pair `P = MAN` and a Schwartz function `f` on `⁰G`, the slices
`u_Y(m) = φ_f(m exp Y)` of the constant term `φ_f = (f̄)^P` of the `K`-conjugation average form a
family `Y ↦ u_Y` of functions on `⁰L = M`, with parameter `Y ∈ 𝔞₀ = 𝔞 ∩ ⁰𝔤`. Under the continuity
statement `ConstantTermContinuityStatement` this family satisfies the three hypotheses of
`ParametricCompactCartanInvariantIntegralStatement` on the Levi group `L = P.leviGroup`: joint
smoothness in `(X, Y)`, Schwartz derivatives in `Y`, and seminorm bounds that are uniform in `Y`.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory RealReductiveGroup
open scoped ContDiff ENNReal NNReal _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A Schwartz function has finite seminorms for every weight, negative ones included: the
weight `(1 + σ)^s` is at most `(1 + σ)^{max s 0}`. -/
theorem schwartzDerivativeSeminorm_lt_top_of_schwartzSpace {R : RealReductiveGroup 𝔸 G}
    {d : R.IwasawaCoordinates} {f : R.zeroGroup → ℂ} (hf : R.schwartzSpace d f)
    (left right : List R.zeroGroupLieAlgebra) (s : ℝ) :
    schwartzDerivativeSeminorm d left right s f < ⊤ :=
  lt_of_le_of_lt (HarishChandraSchwartz.nu_mono (fun _ => R.cartanLength_nonneg _)
    (le_max_left s 0) _) (hf.2 left right (max s 0) (le_max_right s 0))

/-- **The constant-term family satisfies the hypotheses of the parametric regularity theorem.**
Let `P` be a parabolic pair, `L = P.leviGroup`, `f` a Schwartz function on `⁰G` and
`u_Y(m) = φ_f(m exp Y)` for `m ∈ ⁰L` and `Y ∈ 𝔞₀ = P.splitZeroPart`, with `φ_f` the constant term
of the `K`-conjugation average of `f`. Under `ConstantTermContinuityStatement`:

* `(X, Y) ↦ u_Y(m exp X)` is smooth at `(0, Y)` for every `m` and `Y` (clause (a));
* every derivative `m ↦ D^k_Y u(m)(w)` is a Schwartz function on `⁰L` (clause (b));
* every Schwartz seminorm of `m ↦ D^k_Y u(m)(w)` is bounded uniformly in `Y` (clause (c), with
  the weight `max s 0` and the factor `(1 + σ(exp Y))^{max s 0} ≥ 1` dropped).

These are the hypotheses of `ParametricCompactCartanInvariantIntegralStatement` for the group
`L` and the parameter space `𝔞₀`. -/
theorem constantTerm_family_hypotheses (h2i : ConstantTermContinuityStatement.{u, v})
    (P : ParabolicPair R) (d : R.IwasawaCoordinates) (dL : P.leviGroup.IwasawaCoordinates)
    [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure] {f : R.zeroGroup → ℂ}
    (hf : R.schwartzSpace d f) :
    (∀ (g : P.leviGroup.zeroGroup) (a : P.splitZeroPart),
      ContDiffAt ℝ ∞ (fun p : P.leviGroup.zeroGroupLieAlgebra × P.splitZeroPart =>
        (fun (Y : P.splitZeroPart) (m : P.leviGroup.zeroGroup) =>
          P.constantTerm μN (R.conjugationAverage f) (P.leviZeroToSlice m * P.splitZeroExp Y))
          p.2 (g * P.leviGroup.zeroGroupExp p.1)) (0, a)) ∧
    (∀ (k : ℕ) (w : Fin k → P.splitZeroPart) (a : P.splitZeroPart),
      P.leviGroup.schwartzSpace dL (fun g => iteratedFDeriv ℝ k (fun a' =>
        (fun (Y : P.splitZeroPart) (m : P.leviGroup.zeroGroup) =>
          P.constantTerm μN (R.conjugationAverage f) (P.leviZeroToSlice m * P.splitZeroExp Y))
          a' g) a w)) ∧
    (∀ (k : ℕ) (w : Fin k → P.splitZeroPart) (left right : List P.leviGroup.zeroGroupLieAlgebra)
        (s : ℝ) (a₀ : P.splitZeroPart),
      ∃ C : ℝ≥0, ∀ᶠ a in 𝓝 a₀,
        schwartzDerivativeSeminorm dL left right s (fun g => iteratedFDeriv ℝ k (fun a' =>
          (fun (Y : P.splitZeroPart) (m : P.leviGroup.zeroGroup) =>
            P.constantTerm μN (R.conjugationAverage f) (P.leviZeroToSlice m * P.splitZeroExp Y))
            a' g) a w) ≤ C) := by
  obtain ⟨ha, hb, hc⟩ := h2i 𝔸 G R P d dL μN
  refine ⟨fun g a => ha f hf g a, fun k w a => hb f hf k w a, ?_⟩
  intro k w left right s a₀
  obtain ⟨C, n, left', right', s', hC⟩ := hc k w left right (max s 0) (le_max_right s 0)
  have hfin : (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left' i) (right' i) (s' i) f ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.sum_ne_top.2 fun i _ =>
      (schwartzDerivativeSeminorm_lt_top_of_schwartzSpace hf _ _ _).ne)
  refine ⟨((C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left' i) (right' i) (s' i) f).toNNReal,
    Filter.Eventually.of_forall fun Y => ?_⟩
  rw [ENNReal.coe_toNNReal hfin]
  refine le_trans ?_ (hC f hf Y)
  have hw : 1 ≤ ENNReal.ofReal ((1 + R.cartanLength ((P.splitZeroExp Y : R.zeroGroup) : G)) ^
      max s 0) := by
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_rpow (le_add_of_nonneg_right (R.cartanLength_nonneg _)) (le_max_right s 0)
  calc schwartzDerivativeSeminorm dL left right s _
      ≤ schwartzDerivativeSeminorm dL left right (max s 0) _ :=
        HarishChandraSchwartz.nu_mono (fun _ => P.leviGroup.cartanLength_nonneg _)
          (le_max_left s 0) _
    _ = 1 * schwartzDerivativeSeminorm dL left right (max s 0) _ := (one_mul _).symm
    _ ≤ _ := by gcongr

end ParabolicPair

end Langlands.RealReductive

end
