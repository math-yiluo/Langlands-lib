# Singular roots at a compact-regular parameter

For a parameter $\lambda$ on a compact Cartan and a positive system
$\Delta$, `positiveSingularSystem` is the subset of $\Delta$ pairing to
zero with $\lambda$. Assume that $\lambda$ is regular on compact roots.

* `IsRegularOnCompactRoots.lie_eq_zero` proves that two singular root
  spaces commute when their roots are not opposite.
* `orthogonal` gives $\beta(H_\alpha)=0$ for singular roots with
  $\beta\ne\pm\alpha$, where $H_\alpha$ is `corootVector`.
  `corootEvaluation_eq_zero` specializes this to the normalized coroot
  evaluation for distinct positive singular roots.
* If $\lambda$ is also dominant, `simple` shows that all the positive
  singular roots are simple, and `stronglyOrthogonal` excludes sums and
  differences of distinct ones from the root system.

These are consequences of the root space results in `CompactCartanKRootBasis`
and `CompactCartanRhoDominance`. The Cartan involution acts on a singular
root space by $-1$, since a nonzero fixed root vector would give a compact
singular root. It therefore fixes the bracket of two such vectors. For a
nonzero sum of the roots, the bracket must vanish by the same compactness
criterion and additivity of the pairing. Express $H_\alpha$ as a bracket
of opposite root vectors by `exists_bracket_eq_corootVector`. Both
vectors commute with the $\beta$ root space, so the Jacobi identity makes
$H_\alpha$ act trivially there.

If a positive singular root were a sum of two positive roots, dominance
would force both summands to be singular. Both would vanish on the
coroot of the original root, contradicting its self-evaluation of two.
This proves simplicity and rules out a root sum of distinct positive
singular roots. A root difference would decompose one of the two roots,
depending on its sign.
