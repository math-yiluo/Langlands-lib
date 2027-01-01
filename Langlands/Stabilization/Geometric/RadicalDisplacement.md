# The volume factor of radical displacement

This is a derived change of variables for the comparison of ordinary
orbital integrals with a parabolic constant term. See Arthur, *A stable
trace formula I. General expansions*, §1, pp. 16–22, especially (1.4)
and (1.7). If a Levi point $x$ acts on the radical $U$ by conjugation,
take $\alpha(u)=x^{-1}ux$. The identity
$$
 u^{-1}xu=x\,d_\alpha(u),\qquad d_\alpha(u)=\alpha(u)^{-1}u
$$
explains the order of the factors in `twistedConjugationMap`.

For a topological group automorphism $\alpha$, `DisplacementVolume α J`
means that $J$ is a positive finite real number and that every Haar
measure $du$ on $U$ satisfies
$$
 J\,(d_\alpha)_*du=du.
$$

`RadicalDisplacementStatement` concerns second countable, locally compact
Hausdorff groups with their Borel structures. It has two conclusions.

* If the modular character is trivial and $d_\alpha$ is bijective, a
  unique such $J$ exists.
* If $J$ satisfies the volume identity for $\alpha$ and
  $\gamma\beta=\beta\alpha$ for topological group automorphisms
  $\beta,\gamma$ of $U$, then the same $J$ satisfies it for $\gamma$.
  This part needs neither of the extra hypotheses in the first part.

The first conclusion takes bijectivity as input. The result characterizes
the factor by its effect on Haar measures and gives no determinant formula.
