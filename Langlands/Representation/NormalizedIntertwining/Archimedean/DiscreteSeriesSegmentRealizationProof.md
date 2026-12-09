# Realization of the discrete series segment quotients over ℝ and ℂ

The theorem `discreteSeriesSegmentRealization` proves
`DiscreteSeriesSegmentRealizationStatement` from the module `DiscreteSeriesSegmentInputs`:
the realization of Mœglin–Waldspurger (1989), §I.8, printed p. 633, for irreducible
admissible discrete series blocks over `ℝ` and over `ℂ`. For blocks `J_i` that realize
the segment quotients `J(π_i, x_i, x_i + k_i)` and every permutation `w'`, the restricted
family `N(w, w'π', w'λ'(t))` is holomorphic at every `t`, and it has one realization `E(t)`
whose range equals the range of every regular value.

The proof is one application. The theorem `discreteSeriesSegmentRealizationReduction` in
the module `DiscreteSeriesPointRealization` proves that `TemperedHolomorphyStatement`
implies `DiscreteSeriesSegmentRealizationStatement`. The theorem `temperedHolomorphy` in
the module `TemperedHolomorphyProof` proves `TemperedHolomorphyStatement`, the archimedean
case of Mœglin–Waldspurger (1989), §I.1 (2). Applying the first theorem to the second gives
the statement.

A second route also reaches the statement. The theorem
`discreteSeriesSegmentRealization_of_langlandsQuotientImage` in the module
`DiscreteSeriesSegmentRealizationReductionProof` derives it from
`LanglandsQuotientImageStatement`. The theorem `langlandsQuotientImageReduction` derives
that statement from `TemperedHolomorphyStatement` and `ReverseInducedKernelStatement`. The
proof here uses the shorter route.
