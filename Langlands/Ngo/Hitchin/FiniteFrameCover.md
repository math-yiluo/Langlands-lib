# The pointed cover of outer frames

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.4 and §5.4.2,
printed p. 95, takes the image $\Theta$ of geometric monodromy in the
outer automorphism group. The cover $X_\rho$ of the geometric curve is
connected and has a chosen point above $\infty$. It is used to split the
outer action before taking components of the normalized cameral cover.

`Langlands.Ngo.EtaleRightTorsor.FiniteFrameCoverStatement` states two
facts that give this construction for discrete right torsors on the big
étale site.

* For any scheme $X$ and any finite group $D$, a $D$-torsor $\tau$ has
  a finite étale surjection $P\to X$ with a universal section $s$ of
  $\tau$ over $P$. Pullback of $s$ identifies maps $V\to P$ over $X$
  with sections of $\tau$ on every $X$-scheme $V$.
* Let $X$ be connected and locally Noetherian. Fix a geometric point $x$,
  a frame $p$ of a discrete $D$-torsor $\tau$ there and its monodromy
  $\rho$ in the sense of `HasMonodromy`. The group $D$ can be infinite.
  The image $\Theta=\rho(\pi_1(X,x))$ is finite. There is a
  $\Theta$-torsor $\sigma$ with a frame $q$ at $x$ whose monodromy is
  $\rho$ with codomain restricted to $\Theta$. For this choice, there
  is a unique change of group along $\Theta\hookrightarrow D$ sending
  $q$ to $p$. A connected finite étale surjection $P\to X$ represents
  $\sigma$, and a lift of $x$ to $P$ pulls the universal section back
  to $q$.

The formulation separates the finite locally constant sheaf
representability problem from the choice of a pointed reduction.
`EtaleRightTorsor.MonodromyStatement` gives the realization and
comparison of pointed torsors. The restricted homomorphism is
surjective, so the fundamental group acts transitively on the frames at
$x$, which accounts for connectedness of the representing cover.
The universal section condition is the one used by
`ToralTwist.Weyl.deckSections` and `Hitchin.TwistedPointedStrataStatement`.
