# Isolating a simple wall of a compact Cartan

Let $\Delta$ be a positive system of a compact Cartan and $\beta$ a simple
root in it. The form `simpleWallShift` is
\[
  \mu=2\rho_\Delta-\beta=\sum_{\gamma\in\Delta\setminus\{\beta\}}\gamma.
\]
This choice comes from deleting one summand of the regular integral shift
in `CompactCartanIntegralShift`. Both $2\rho_\Delta$ and $\beta$ are
analytically integral, hence so is $\mu$.

The sum kills the coroot vector of $\beta$. Indeed, the remaining root
spaces together are invariant under the raising and lowering operators for
$\beta$. A downward step to a negative root would decompose $\beta$ as a
sum of two positive roots, and a step to $\beta$ from $2\beta$ is excluded
by reducedness. The trace of the commutator vanishes on this space, as in
`sum_roots_apply_eq_zero_of_ad_invariant` in `CompactCartanRhoDominance`.

For a group of inner type, the pairing with every other positive root is
strictly positive. For another simple root, use the nonpositive pairing
between distinct simple roots and strict dominance of $2\rho_\Delta$.
A counterexample with minimal imaginary value at the regular point defining
$\Delta$ would therefore split into two smaller positive roots. The pairings
add by symmetry of the trace-form pairing. Both summands would have to equal
$\beta$, again contradicting reducedness.

`simpleWallShift_onePair` starts with $\lambda$ dominant for $\Delta$,
vanishing on the chosen wall, with $\lambda-\rho_\Delta$ analytically
integral. Adding $\mu$ preserves these conditions and makes every positive
root apart from $\beta$ strict. Negating roots accounts for all roots outside
$\Delta$, so the singular roots are precisely $\pm\beta$.

For connected groups and noncompact $\beta$,
`exists_adjacent_limits_simpleWallShift` applies
`IsSingularOnlyAt.exists_adjacent_limits` from `CayleyOnePairRealization`.
It gives unitary limits at **the shifted parameter** in the two chambers
$\Delta$ and $(\Delta\setminus\{\beta\})\cup\{-\beta\}$. This construction
does not assert that both limits remain nonzero upon translation back.
