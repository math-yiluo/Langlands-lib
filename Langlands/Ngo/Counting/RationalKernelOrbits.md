# Rational cosets for a class in the cohomological kernel

`RationalKernelOrbitsStatement` combines the kernel criterion and Frobenius descent
used in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2, p. 145.
It isolates the group action in the passage from a fixed twist to the rational
cosets in the category $O_\xi$. The orbit condition is a predicate $R$ on
$G(E)$, so the statement does not require a particular Lie algebra or assert
an orbital integral formula.

Here $E=K((t))$ for algebraically closed $K$. We use a valuation-ring preserving
identification with the completed unramified extension of the local field $F$,
the given identification of the valuation ring with power series over $K$,
and the transported geometric Frobenius $\tau$. A torus $T$ embeds as a closed
subgroup of an affine locally finite type group $G$. Their integral models $M,N$
are smooth with geometrically connected fibres. Write $t:T(E)\to G(E)$ for the
embedding on points, $i:G(F)\to G(E)$ for scalar extension and $\rho$ for
Frobenius on $G(E)$. The hypotheses include a completed point map, the action
$s$ on geometric twists and a comparison $a$ taking torus cohomology classes
to Frobenius coinvariants.

Let $\kappa$ be the projection from $T(E)$ to geometric twists and $\pi$ its
restriction to $T(F)$. The geometric set $X$ carries an action of the twists
and a bijection $\delta$. It embeds by $D$ in $G(E)/N(\mathcal O_E)$ with
image described exactly on representatives by $R$. The embedding intertwines
$\delta$ with Frobenius and the action of $\kappa(z)$ with left multiplication
by $t(z)$.

* The image of $\pi$ is the fixed subgroup of $s$, and its kernel is
  $M(\mathcal O_F)$.
* Each $c\in H^1(F,T)$ mapping to the neutral class in $H^1(F,G)$ admits $z$
  with $a(c)=[\kappa(z)]$. For every such $z$ one can solve $t(z)\rho(g)=g$.
  `HasRationalCosets` includes existence of representatives of twisted fixed
  points satisfying this equation and their uniqueness up to right translation
  by a unique rational integral element.
* For any solution $g$, the elements $m$ with $\kappa(z)\delta(m)=m$ correspond
  bijectively to cosets $hN(\mathcal O_F)$ satisfying $R(g i(h))$, with
  $D(m)=g i(h)N(\mathcal O_E)$. The unique homomorphism $d:T(F)\to G(F)$ with
  $t(x_E)g=g i(d(x))$ is injective. The bijection identifies the arrow relation
  for $\pi(x)$ with that for $d(x)$ on these cosets.
* Changing $z,g$ to $z',g'$ for the same class gives $y\in T(E)$ and $h\in G(F)$
  with $z'=yz\tau(y)^{-1}$ and $t(y)g=g'i(h)$. The resulting homomorphism is
  $d'(x)=h d(x)h^{-1}$.
