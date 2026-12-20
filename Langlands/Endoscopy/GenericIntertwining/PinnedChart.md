# The original maximal coefficient from the opposite pinning

This is a conditional comparison for AGIKMS, arXiv:2410.13504v3, §§2.3 and 2.6–2.7. It identifies the role of the simultaneous change of character in (S1′) when the opposite representative is computed by rank-one integrals.

`PairAssembly.constituents` uses the actual ground-field pairs. For an exchange there is one induced tensor constituent. For a terminal maximal step there are the induced tensor constituent and the second constituent of weight two. `grades_eq` identifies the original gamma list, and `oppositeGrades` evaluates the same pairs with the conjugate additive character.

Write $C$ for the scalar of the corresponding `SpectralStep`. For a lift $\tau$ of $-1$ by reciprocity, `opposite_scalar` proves

$$
 \lambda(w,\bar\psi)^{-1}\prod_i\gamma_i(i d z,\bar\psi)
 =\frac{\prod_i\det(r_i(\tau))}{\operatorname{baseSign}(\tau,x)} C(z),
$$

with $r_i$ the underlying Weil actions of the constituents and $x$ the inversion line of this step. This follows from `GradedPair.shahidi_opposite` and `PairAssembly.shahidi_eq`. The quotient on the right is `multiplier`. The denominator uses the conjugate Weyl factor in (S1′).

`ShiftData` gives the central discrepancy of the representatives, a lift $\tau$, the scalar action of the inverse discrepancy in normalized induction by precisely this multiplier, the two integral formulas and the matching quotient measures. `ShiftData.transfer` uses `CentralShift.coefficient` to transfer the opposite identity to the original segment. It needs no rank-one decomposition, and the spectral system may use a different universe for its representation spaces.

`PinnedChart` specializes to the universe of the rank-one formulas. It additionally requires the shifted segment to admit a `ChartReduction` at the given parameter. The inversion fields must agree up to permutation, the list of weights must cover the regraded constituents without repetition, and the grouped gamma values must match the opposite ground-field values grade by grade. `PinnedChart.coefficient` applies the rank-one calculation, replaces the list by these values, and transfers to the original integral. The resulting equation is $C(z)\Omega'(Jf)=\Omega(f)$ on all sections. Existence of the charts, the central character identity, the gamma comparisons and analytic continuation for arbitrary inducing representations are outside this calculation.
