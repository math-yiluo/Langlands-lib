# The central image in the rational untwisting construction

`CentralUntwistingStatement` treats the final pullback in
Mœglin–Waldspurger, volume I, III.2.3, pp. 325–326. We restrict to
a finite extension $F$ of $\mathbf Q_p$ for a prime $p$, represented
by `PadicField p` with its canonical topology. The archimedean cases
allowed by III.2.2, p. 322, are outside this statement. In the notation of
that proof the inputs $H,D$ here are the preliminary $H',D'$. We are
given the rational twisting extension in the chart of a chosen rational
base point, with quotient map induced by $q:H\to D$. We also require
a central map $z:Z\to H$ from a torus such that $q\circ z$ is surjective
as a morphism of schemes. The preliminary extension and this condition
on the centre are hypotheses.

Write $t$ for the lift of the base point. The subgroup to be realized
consists of all $q(c)q(t)^m$ with $c$ in the centre of $H(F)$ and
$m\in\mathbf Z$. There is no hypothesis on its index or openness.
The conclusion gives a torus $P$ and a homomorphism $f:P\to D$ with
torus kernel and with exactly this rational image.

The subgroup $W$ of pairs $(h,y)$ with $q(h)=f(y)$ is closed in the
product of the rational point spaces. The statement identifies it
multiplicatively with the rational points of the scheme fibre product
by the two projections. In the subgroup topology on $W$, it constructs
the new rational extension with the specified inclusion, quotient and
twisting element. `TwistExtension.Untwists` includes surjectivity onto
$P(F)$, generation by central images and the distinguished element,
the twisted fibre chart, and the rational comparisons (1)–(3). The
point identification is an abstract group isomorphism. This assertion
does not address quasi-splitness of the new ambient algebraic group.
