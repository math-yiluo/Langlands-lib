# Arithmetic constraints on two exceptional places

`KPTraceCoverData.HasPairedBounds` is a consequence of the two mixed trace
identities of `HasPairedCancellation`. It keeps one family of copies of
discrete automorphic subspaces with prescribed central action in $\mathcal B$.
The index sets $B,W,J$ have precisely the respective failures $\{b\}$,
$\{w\}$, $\{b,w\}$ of the local lift. Marked indices $i\in B$, $j\in W$
also satisfy `HasExactExceptions`. Use local splittings and Haar measures
at the two places to define the isotypic distributions $\chi_k,\psi_k$.
Write $p=\chi_j$ and $q=\psi_i$.

On tests $y,t$ supported in the respective elliptic power loci, a common
$z\in\mathbb Q^\times$ gives the three sums in `HasKPPairedScalar`,

$$
\sum_B\chi_k(y)=zp(y),\qquad \sum_W\psi_k(t)=zq(t),\qquad
\sum_J\chi_k(y)\psi_k(t)=-zp(y)q(t).
$$

The condition also imposes `HasKPLevelBounds` in both orders. For example,
there must be a supported test with integral values $x_k=\chi_k(y)$ and
$x_j>0$, and some $\psi_k$ in $W$ must be nonzero. Given finitely many
indices $l$ of $W$ with nonzero $\psi_k$, take sufficiently small compact
open levels at $w$. Values $d_k$ of $\psi_k$ at the corner identity are
natural numbers, positive on $l$. For **every** such integral test the set
$s$ of $k\in J$ with $x_k<0$ and $d_k>0$ is finite and

$$
\sum_{k\in s}(-x_k)d_k\ \ge\ x_j\sum_{k\in l}d_k.
$$

`isotypic_integral_span` supplies simultaneous integral tests for any family
with the fixed central action. For every nonzero character choose an
irreducible admissible model, apply `finite_scalar` to identify its central
action, and use `hasKPIntegralSpan_of_fixedCentre`. Zero characters need no
model. `HasPairedCancellation.bounds` applies `rational_scalar` at $b$ and
`level_bounds` in both orders, using the model of each nonzero opposite
character.

Under the hypotheses of `uniqueFiniteLift_iff_pairedControl`, including
matched source powers, local lifts and switching transfer at three distinct
auxiliary places, `uniqueFiniteLift_iff_pairedBounds` characterizes the
unique finite lift by a complete orthogonal family of irreducible subspaces
with lift isolation and no such arithmetic configuration. Excluding the
bounds excludes mixed cancellation. Conversely uniqueness rules out the
marked member at $w$ since it matches at $a,b$ and almost everywhere but
fails at $w$. This argument does not recover mixed identities from bounds.
