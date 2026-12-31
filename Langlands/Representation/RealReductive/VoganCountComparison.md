# Comparing cuspidal and standard summand counts

This internal criterion concerns the individual Harish-Chandra modules in
Vogan, *Representations of Real Reductive Lie Groups* (1981), Theorem
6.6.15, printed pp. 420–421. `CuspidalInductionStages.alignedCount` is
the number of terms in the covered standard family associated with the
full parabolic and the matching character. Its construction uses the
full split exponent and its nonpositive real part on positive trace duals.

For the general pair-module comparison, suppose two totals $X$ and $Y$
are equivalent. Assume each right term $H_b$ has a compact type occurring
with multiplicity one in $Y$. Its multiplicity in $X$ is also one, so
`unique_piece` singles out a left term $F_a$. Take a nonzero intertwiner
into $H_b$ from the type, include it into $Y$, and transport to $X$.
Every projection to a term other than $F_a$ vanishes, since a nonzero
projection would exhibit a second occurrence. Expansion in the left
direct sum now puts every value in the included copy of $F_a$. A nonzero
value gives the shared vector needed by `VoganSharedBlocks`.

If each left term has invertible stabilizers, the resulting assignment
injects the right indices into the left ones. Under the reverse count
inequality `IsPairModuleDirectSum.count_comparison` also gives a bijection
in the opposite direction and an equivalence of terms at each index.

For cuspidal stages with a Vogan cuspidal representation and matching data,
change of polarization identifies the full module with the covered total.
The refined standard decomposition of the latter supplies the compact types.
Connected real points imply inner type, so the induced cuspidal terms are
admissible with smallest nonzero submodules and have invertible stabilizers.
Thus `CuspidalInductionSummands.count_comparison` proves that the aligned
count is at most the cuspidal count. Given the reverse inequality, it
transports the refined decomposition to the actual cuspidal terms.
`cuspidalComparison_of_count` packages this sufficient condition for
`VoganCuspidalComparisonStatement`. The reverse inequality remains a premise.
