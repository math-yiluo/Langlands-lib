# Aligning a quasi-split inner identification

`Langlands.GroupScheme.QuasiSplitInnerAlignmentStatement` concerns two
quasi-split groups $G,H$ over a field $k$ and a local isomorphism $\varphi$
from $G$ to $H$ on a finite Galois extension $L/k$. Assume that for every
$\sigma\in\mathrm{Gal}(L/k)$ the change of $\varphi$ along $\sigma$ is
precomposition by conjugation by some $g_\sigma\in G(L)$. This condition
is imposed on all test schemes over the cover.

There is an isomorphism $e:G\to H$ over $k$ such that for each
algebraically closed extension $E/L$ a single $g\in G(E)$ gives
$$e_E=\varphi_E\circ\operatorname{Int}(g)$$
on all test schemes over $E$.

This internal refinement of uniqueness of quasi-split inner forms keeps
track of the original identification. It is designed for comparisons of
Killing forms on individual factors, where one wants to identify a
quasi-split group with a particular product model compatibly with the
geometric comparison. The source of the correction is the descent
argument through the stabilizer of a rational Borel in the adjoint group.
