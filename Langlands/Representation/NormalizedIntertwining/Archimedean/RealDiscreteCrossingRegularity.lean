import Langlands.Representation.Archimedean.RealLanglandsRankOneReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscretePairReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRankOneMoments
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonRefinementIntegral

/-!
# Real discrete-series character crossings

The exponents in the character support of each real unitary discrete block have real
parts congruent to either sign of its discrete parameter modulo integers. Every
crossing of the two character supports therefore has a nonzero real rank-one chart
regularizer off the lattice in Mœglin–Waldspurger, Lemma I.4 (ii).
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean Geometric

noncomputable section

private theorem realBlockSupport_discreteParameter_congr (d : RealBlock)
    (hd : realParameterSystem.IsDiscrete d) {x : ℂ} (hx : x ∈ realBlockSupport d) :
    ∃ k l : ℤ, x.re + realDiscreteParameter d = (k : ℝ) ∧
      x.re - realDiscreteParameter d = (l : ℝ) := by
  cases d with
  | character c =>
    have hc : c.exponent.re = 0 := hd.1
    simp only [realBlockSupport, List.mem_singleton] at hx
    subst x
    exact ⟨0, 0, by simp [realDiscreteParameter, hc], by simp [realDiscreteParameter, hc]⟩
  | induced c =>
    have hc : c.exponent.re = 0 := hd.1
    have hw : 0 < c.weight := hd.2
    have hwReal : 0 < (c.weight : ℝ) := by exact_mod_cast hw
    simp only [realBlockSupport, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨c.weight, 0, ?_, ?_⟩ <;>
        simp [realDiscreteParameter, hc, abs_of_pos hwReal]
    · refine ⟨0, -c.weight, ?_, ?_⟩
      · simp [realDiscreteParameter, hc, abs_of_pos hwReal]
      · simp [realDiscreteParameter, hc, abs_of_pos hwReal]
        ring

/-- Every real rank-one crossing between the two discrete block supports has a
nonzero chart regularizer off the Mœglin–Waldspurger lattice. -/
theorem realDiscreteCrossing_chartRegularizer_ne_zero (d e : RealBlock)
    (hd : realParameterSystem.IsDiscrete d) (he : realParameterSystem.IsDiscrete e)
    {z x y : ℂ} (hx : x ∈ realBlockSupport d) (hy : y ∈ realBlockSupport e)
    (hz : ∀ l : ℤ, z.re - (realDiscreteParameter d + realDiscreteParameter e) ≠ (l : ℝ)) :
    RealRankOneMoments.chartRegularizer (z + x - y) ≠ 0 := by
  obtain ⟨k, _, hx', _⟩ := realBlockSupport_discreteParameter_congr d hd hx
  obtain ⟨_, j, _, hy'⟩ := realBlockSupport_discreteParameter_congr e he hy
  apply RealRankOneMoments.chartRegularizer_ne_zero
  intro l hl
  simp only [Complex.sub_re, Complex.add_re] at hl
  apply hz (l - k + j)
  push_cast
  linarith

/-- The product of real elementary regularizers over the character positions
of two blocks, with \(z\) the difference of the block twists. -/
def realPairChartDenominator (d e : RealBlock) (z : ℂ) : ℂ :=
  ∏ i : Fin (realBlockSupport d).length, ∏ j : Fin (realBlockSupport e).length,
    RealRankOneMoments.chartRegularizer (z + (realBlockSupport d).get i -
      (realBlockSupport e).get j)

theorem differentiable_realPairChartDenominator (d e : RealBlock) :
    Differentiable ℂ (realPairChartDenominator d e) := by
  unfold realPairChartDenominator
  apply Differentiable.fun_finsetProd
  intro i _
  apply Differentiable.fun_finsetProd
  intro j _
  exact RealRankOneMoments.differentiable_chartRegularizer.comp
    ((differentiable_id.add_const _).sub_const _)

theorem realPairChartDenominator_ne_zero (d e : RealBlock)
    (hd : realParameterSystem.IsDiscrete d) (he : realParameterSystem.IsDiscrete e)
    {z : ℂ}
    (hz : ∀ l : ℤ, z.re - (realDiscreteParameter d + realDiscreteParameter e) ≠ (l : ℝ)) :
    realPairChartDenominator d e z ≠ 0 := by
  unfold realPairChartDenominator
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact realDiscreteCrossing_chartRegularizer_ne_zero d e hd he
    (List.get_mem ..) (List.get_mem ..) hz

/-- The product of regularizers of the refined swap depends on the two
character lists only through their exponent supports. -/
theorem realPairChartDenominator_eq_refinement {N : ℕ} (B : BlockShape N)
    {i j : Fin B.length} (hij : (j : ℕ) = (i : ℕ) + 1) {d e : RealBlock}
    (x : ∀ k : Fin B.length, Fin (B.size k) → ℂ)
    (hi : (List.ofFn (x i)).Perm (realBlockSupport d))
    (hj : (List.ofFn (x j)).Perm (realBlockSupport e))
    (s : Fin B.length → ℂ) :
    (∏ p ∈ permutationInversions N (coordinatePerm B (Equiv.swap i j)),
      RealRankOneMoments.chartRegularizer
        (s (blockIndex B p.1) - s (blockIndex B p.2) +
          x (blockIndex B p.1) (B.indexEquiv.symm p.1).2 -
          x (blockIndex B p.2) (B.indexEquiv.symm p.2).2)) =
      realPairChartDenominator d e (s i - s j) := by
  have hprod {m : ℕ} {v : Fin m → ℂ} {xs : List ℂ} (h : (List.ofFn v).Perm xs)
      (f : ℂ → ℂ) : (∏ a, f (v a)) = ∏ a : Fin xs.length, f (xs.get a) := by
    have h' := (h.trans (List.Perm.of_eq (List.ofFn_get xs).symm)).map f
    simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_apply] using h'.prod_eq
  let u (a b : Fin N) :=
    RealRankOneMoments.chartRegularizer
      (s (blockIndex B a) - s (blockIndex B b) +
        x (blockIndex B a) (B.indexEquiv.symm a).2 - x (blockIndex B b) (B.indexEquiv.symm b).2)
  change (∏ p ∈ permutationInversions N (coordinatePerm B (Equiv.swap i j)), u p.1 p.2) = _
  rw [prod_singletonRefinement_adjacentSwap B hij u]
  have hidx (k : Fin B.length) (a : Fin (B.size k)) :
      B.indexEquiv.symm (B.index k a) = ⟨k, a⟩ := B.indexEquiv.symm_apply_apply _
  let f (α β : ℂ) := RealRankOneMoments.chartRegularizer (s i - s j + α - β)
  calc
    _ = ∏ a, ∏ b, f (x i a) (x j b) := by
      apply Finset.prod_congr rfl
      intro a _
      apply Finset.prod_congr rfl
      intro b _
      let g (p q : B.Index) := RealRankOneMoments.chartRegularizer
        (s p.1 - s q.1 + x p.1 p.2 - x q.1 q.2)
      change g (B.indexEquiv.symm (B.index i a)) (B.indexEquiv.symm (B.index j b)) =
        g ⟨i, a⟩ ⟨j, b⟩
      rw [hidx i a, hidx j b]
    _ = ∏ a, ∏ b : Fin (realBlockSupport e).length, f (x i a) ((realBlockSupport e).get b) := by
      apply Finset.prod_congr rfl
      intro a _
      exact hprod hj (f (x i a))
    _ = _ := hprod hi (fun α => ∏ b, f α ((realBlockSupport e).get b))

/-- A presentation of the two-block swap integral with the product of the
crossing regularizers implies real discrete-pair holomorphy. -/
theorem real_discretePair_of_characterSupportDenominator
    (hswap : ∀ (a : ℝˣ) (N : ℕ) (B : BlockShape N), B.length = 2 →
      ∀ (π : Blocks ℝ B) (d : Fin B.length → RealBlock),
      (∀ k, (π k).IsIrreducibleAdmissible ∧ IsRealLanglandsParameter (π k) [d k] ∧
        realParameterSystem.IsDiscrete (d k)) →
      ∀ (i j : Fin B.length), (j : ℕ) = (i : ℕ) + 1 →
      ∃ P : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
          (permutedParameter (Equiv.swap i j)),
        IsUnnormalizedPresentation (realParameterSystem.selfDualMeasure a)
          (Equiv.swap i j) π P ∧
        ∀ s, P.den s = realPairChartDenominator (d i) (d j) (s i - s j)) :
    DiscretePairHolomorphyFor ℝ realParameterSystem := by
  intro a N B hB π t hπ σ s hs
  have hD (k : Fin B.length) := (hπ k).2
  choose d hp hd ht using hD
  change ∀ k, realDiscreteParameter (d k) = t k at ht
  obtain ⟨i, j, hij, rfl | rfl⟩ := pair_perm_eq_one_or_swap hB σ
  · exact normalizedHolomorphicAt_one realParameterSystem a π s (ds := fun k => [d k]) hp
  · obtain ⟨P, hP, hden⟩ := hswap a N B hB π d (fun k => ⟨(hπ k).1, hp k, hd k⟩) i j hij
    refine real_discretePair_of_unnormalized (fun k => (hπ k).2) hs
      ⟨P, hP, ?_⟩
    change P.den s ≠ 0
    rw [hden]
    apply realPairChartDenominator_ne_zero (d i) (d j) (hd i) (hd j)
    rw [ht, ht]
    exact hs i j (by omega)

end

end Langlands.NormalizedIntertwining.Archimedean
