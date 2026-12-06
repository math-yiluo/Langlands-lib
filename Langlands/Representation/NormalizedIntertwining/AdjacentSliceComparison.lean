import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison
import Langlands.Representation.NormalizedIntertwining.AdjacentNormalizingFactor
import Langlands.Representation.NormalizedIntertwining.AdjacentParameter
import Langlands.Representation.Plancherel.RationalUnramifiedVectorCancellation

/-! # Restriction to the active parameter of an adjacent intertwiner -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel Plancherel.UnramifiedOperatorFamily
open scoped _root_.Topology

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- Polynomial vector families that agree locally in the complex parameters agree at
every complex parameter. The vector space needs only its algebraic linear structure. -/
theorem polynomial_eq_at_parameters_of_eventuallyEq {ι : Type} [Fintype ι]
    {V : Type uW} [AddCommGroup V] [Module ℂ V] {f g : ParameterCharacter T ι → V}
    (hf : letI := T.topology; IsPolynomialOn Set.univ (fun χ => f χ.val))
    (hg : letI := T.topology; IsPolynomialOn Set.univ (fun χ => g χ.val))
    {s₀ : ι → ℂ}
    (he : (fun s => f (parameterPoint T s)) =ᶠ[𝓝 s₀] fun s => g (parameterPoint T s))
    (s : ι → ℂ) : f (parameterPoint T s) = g (parameterPoint T s) := by
  let := T.topology
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  obtain ⟨bf, hbf⟩ := (isPolynomialOn_scalar_iff _).mp (hf.linearMap ℓ)
  obtain ⟨bg, hbg⟩ := (isPolynomialOn_scalar_iff _).mp (hg.linearMap ℓ)
  have hbf' (t : ι → ℂ) :
      ℓ (f (parameterPoint T t)) = regularEval T bf t := hbf ⟨_, Set.mem_univ _⟩
  have hbg' (t : ι → ℂ) :
      ℓ (g (parameterPoint T t)) = regularEval T bg t := hbg ⟨_, Set.mem_univ _⟩
  have he' : (fun t => regularEval T bf t) =ᶠ[𝓝 s₀] fun t => regularEval T bg t := by
    filter_upwards [he] with t ht
    exact (hbf' t).symm.trans ((congrArg ℓ ht).trans (hbg' t))
  have hall := (analyticOnNhd_regularEval T bf).eq_of_eventuallyEq
    (analyticOnNhd_regularEval T bg) he'
  rw [map_sub, hbf', hbg', congrFun hall s, sub_self]

variable {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV} T B} {i j : Fin B.length}

private theorem adjacent_ne (hij : j.val = i.val + 1) : i ≠ j := by
  intro h
  subst j
  omega

private theorem adjacent_convergence (hij : j.val = i.val + 1) {s : Fin B.length → ℂ}
    {c : ℝ} (hs : c < (s i - s j).re) :
    ∀ ij ∈ permutationInversions B.length (Equiv.swap i j), c < (s ij.1 - s ij.2).re := by
  intro ij h
  rw [permutationInversions_adjacentSwap hij.symm, Finset.mem_singleton] at h
  simpa only [h] using hs

private theorem exists_adjacentSlice_in_halfSpace (hij : j.val = i.val + 1) (c : ℝ) :
    ∃ z, c < ((adjacentSlice i z) i - (adjacentSlice i z) j).re := by
  let z : Unit → ℂ := fun _ => ((c + 1 : ℝ) : ℂ)
  refine ⟨z, ?_⟩
  change c < (adjacentDifference i j (adjacentSlice i z) ()).re
  rw [adjacentDifference_slice (adjacent_ne hij)]
  change c < (((c + 1 : ℝ) : ℂ)).re
  simp only [Complex.ofReal_re]
  linarith

namespace RationalFamily

variable (P : RationalFamily π (permutedBlocks (Equiv.swap i j) π) id
  (permutedParameter (Equiv.swap i j)))

/-- Restriction of an adjacent rational presentation to the line on which only
the parameter of block `i` varies. -/
def adjacentSliceRestriction (h : ∃ z, P.IsRegularAt (adjacentSlice i z)) :
    RationalFamily π (permutedBlocks (Equiv.swap i j) π) (adjacentSlice i)
      (fun z => permutedParameter (Equiv.swap i j) (adjacentSlice i z)) where
  den := pullbackRegularParameter (adjacentSliceCoordinates T i)
    (adjacentSliceCoordinates_kernel T i) P.den
  den_ne_zero := by
    obtain ⟨z, hz⟩ := h
    refine ⟨z, ?_⟩
    change regularEval T P.den (adjacentSlice i z) ≠ 0 at hz
    simpa only [regularEval, pullbackRegularParameter_apply,
      pullbackParameterCharacter_adjacentSlice] using hz
  chartNumerator χ := P.chartNumerator (pullbackParameterCharacter (adjacentSliceCoordinates T i)
    (adjacentSliceCoordinates_kernel T i) χ)
  chartNumerator_polynomial := isPolynomialOperatorOn_pullbackParameter
    (adjacentSliceCoordinates T i) (adjacentSliceCoordinates_kernel T i) P.chartNumerator_polynomial
  num z := P.num (adjacentSlice i z)
  chart z f := by
    rw [pullbackParameterCharacter_adjacentSlice]
    exact P.chart (adjacentSlice i z) f

/-- The convergence half-space meets the adjacent parameter line, where the original
unnormalized denominator is nonzero. -/
theorem exists_isRegularAt_adjacentSlice [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    (hij : j.val = i.val + 1) (hP : IsUnnormalizedPresentation μ (Equiv.swap i j) π P) :
    ∃ z, P.IsRegularAt (adjacentSlice i z) := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨z, hz⟩ := exists_adjacentSlice_in_halfSpace hij c
  exact ⟨z, (hc _ (adjacent_convergence hij hz)).1⟩

set_option maxHeartbeats 600000 in
/-- The original compact numerator and its value at the active slice parameter agree
after cross-multiplication by their denominators on actual compact restrictions. -/
theorem adjacentSlice_cleared [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    (hBorel : letI := T.topology; BorelSpace F.Carrier)
    (hij : j.val = i.val + 1) (hP : IsUnnormalizedPresentation μ (Equiv.swap i j) π P)
    {u : Fin B.length → ℂ} (f : induced T B π u) (s : Fin B.length → ℂ) :
    let t := adjacentSlice i (adjacentDifference i j s)
    P.denAt t • P.chartNumerator (parameterPoint T s) (compactRestriction f) =
      P.denAt s • P.chartNumerator (parameterPoint T t) (compactRestriction f) := by
  let := T.topology
  let a := adjacentSliceCoordinates T i
  let ha := adjacentSliceCoordinates_kernel T i
  let b := adjacentDifferenceCoordinates T i j
  let hb := adjacentDifferenceCoordinates_kernel T i j
  let restrict := pullbackRegularParameter a ha
  let lift := pullbackRegularParameter b hb
  let pull (χ : ParameterCharacter T (Fin B.length)) :=
    pullbackParameterCharacter a ha (pullbackParameterCharacter b hb χ)
  let slice (s : Fin B.length → ℂ) := adjacentSlice i (adjacentDifference i j s)
  have hpull (s : Fin B.length → ℂ) : pull (parameterPoint T s) = parameterPoint T (slice s) := by
    simp only [pull, slice, a, b, pullbackParameterCharacter_adjacentDifference T (adjacent_ne hij),
      pullbackParameterCharacter_adjacentSlice]
  let v := compactRestriction f
  let lhs (χ : ParameterCharacter T (Fin B.length)) :=
    (lift (restrict P.den)).val χ • P.chartNumerator χ v
  let rhs (χ : ParameterCharacter T (Fin B.length)) :=
    P.den.val χ • P.chartNumerator (pull χ) v
  have hl : IsPolynomialOn Set.univ (fun χ => lhs χ.val) :=
    (P.chartNumerator_polynomial v).regular_smul (lift (restrict P.den))
  have hr : IsPolynomialOn Set.univ (fun χ => rhs χ.val) :=
    ((isPolynomialOperatorOn_pullbackParameter b hb
      (A := fun χ => P.chartNumerator (pullbackParameterCharacter a ha χ))
      (isPolynomialOperatorOn_pullbackParameter a ha P.chartNumerator_polynomial)) v).regular_smul P.den
  have hl_at (s : Fin B.length → ℂ) :
      lhs (parameterPoint T s) = P.denAt (slice s) • P.chartNumerator (parameterPoint T s) v := by
    change P.den.val (pull (parameterPoint T s)) • _ = _
    rw [hpull]
    rfl
  have hr_at (s : Fin B.length → ℂ) :
      rhs (parameterPoint T s) = P.denAt s • P.chartNumerator (parameterPoint T (slice s)) v := by
    dsimp only [rhs]
    rw [hpull]
    rfl
  obtain ⟨c, hc⟩ := hP
  obtain ⟨z₀, hs₀⟩ := exists_adjacentSlice_in_halfSpace hij c
  let s₀ := adjacentSlice i z₀
  have hopen : IsOpen {s : Fin B.length → ℂ | c < (s i - s j).re} :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply i).sub (continuous_apply j)))
  have hloc : (fun s => lhs (parameterPoint T s)) =ᶠ[𝓝 s₀] fun s => rhs (parameterPoint T s) := by
    filter_upwards [hopen.mem_nhds hs₀] with s hs
    let t := slice s
    have hst : t i - t j = s i - s j :=
      congrFun (adjacentDifference_slice (adjacent_ne hij) (adjacentDifference i j s)) ()
    obtain ⟨hsreg, hsint⟩ := hc s (adjacent_convergence hij hs)
    have ht : c < (t i - t j).re := by rw [hst]; exact hs
    obtain ⟨htreg, htint⟩ := hc t (adjacent_convergence hij ht)
    let fₛ := extendParameter f s
    have he := compactRestriction_adjacent_integral_eq μ hBorel hij hst hsint htint fₛ
    change compactRestriction ((P.denAt s)⁻¹ • P.num s fₛ) =
      compactRestriction ((P.denAt t)⁻¹ • P.num t (extendParameter fₛ t)) at he
    simp only [map_smul, P.chart] at he
    change (P.denAt s)⁻¹ • P.chartNumerator (parameterPoint T s) (compactRestriction fₛ) =
      (P.denAt t)⁻¹ • P.chartNumerator (parameterPoint T t)
        (compactRestriction (extendParameter fₛ t)) at he
    rw [compactRestriction_extendParameter fₛ t, show compactRestriction fₛ = v from
      compactRestriction_extendParameter f s] at he
    rw [hl_at, hr_at]
    change P.denAt t • P.chartNumerator (parameterPoint T s) v =
      P.denAt s • P.chartNumerator (parameterPoint T t) v
    rw [← smul_inv_smul₀ hsreg (P.chartNumerator (parameterPoint T s) v),
      ← smul_inv_smul₀ htreg (P.chartNumerator (parameterPoint T t) v)]
    rw [smul_comm (P.denAt t) (P.denAt s), he]
  exact (hl_at s).symm.trans ((polynomial_eq_at_parameters_of_eventuallyEq hl hr hloc s).trans (hr_at s))

end RationalFamily

end Langlands.NormalizedIntertwining
