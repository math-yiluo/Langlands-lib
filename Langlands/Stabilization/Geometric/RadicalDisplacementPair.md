# The geometric mean of the two displacement volumes

`RadicalDisplacementPairStatement` gives an intrinsic expression for the
radical part of the normalized factor in local Levi induction. It is a
derived calculation for the orbital normalization and induction in Arthur,
*A stable trace formula I. General expansions*, §1, pp. 16–22, (1.4)
and (1.7).

Let $U$ be a locally compact second countable Hausdorff group with its
Borel structure and let $\alpha$ be a topological automorphism of $U$.
Write $d_\alpha(u)=\alpha(u)^{-1}u$. A displacement volume $J$ is a
positive scalar such that $J(d_\alpha)_*du=du$ for every Haar measure.
`SymmetricVolume α t` means that displacement volumes $J,K$ for
$\alpha,\alpha^{-1}$ exist with $t=\sqrt{JK}$.

If the modular character of $U$ is trivial and $J$ is a displacement
volume for $\alpha$, write $\Delta=\mathrm{mulEquivHaarChar}(\alpha^{-1})$.
Then $\Delta J$ is a displacement volume for $\alpha^{-1}$ and
$$
 \mathrm{SymmetricVolume}(\alpha,t)\quad\Longleftrightarrow\quad
 t=\sqrt{\Delta}\,J.
$$
The condition `SymmetricVolume` is unchanged by inversion of $\alpha$
and by transport through a topological group isomorphism to another such
group intertwining the actions. These last two equivalences also hold
without the unimodularity hypothesis.
