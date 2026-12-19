# Torus cohomology and completed Picard twists

`CompletedTorusComparisonStatement` gives a point-group form of the torus
comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma
8.2.4 (printed p. 143), with a cocharacter formula motivated by Lemma
3.9.4 (p. 51). It takes any nonarchimedean local field $F$, a lift of
geometric Frobenius, a torus $T$ and a smooth affine integral model $M$
with geometrically connected fibres.

Let $L$ be the completion of the maximal unramified extension, $s$ the
induced Frobenius on $P=T(L)/M(\mathcal O_L)$, and $Y$ the geometric
cocharacter lattice. The statement supplies an extension map $j$ on
inertia-fixed points and an identification of the quotient for a bounded
model's identity component with $Y_I$. Projection from $P$ gives a map
$q$ to $Y_I$ which computes the Kottwitz image on unramified points.

For these choices the two isomorphisms have explicit characterizations.

* Each locally constant Galois cocycle restricts to a coboundary on
  inertia. After killing this restriction, evaluate at the chosen lift,
  apply $j$ and pass to $P$ and then to twists. This gives the unique
  comparison $H^1(F,T)\simeq (P_s)_{\rm tors}$ with that formula.
* For a representative $p\in P$, lift $q(p)$ to $Y$ and take its class in
  $Y_\Gamma$. This characterizes the isomorphism $P_s\simeq Y_\Gamma$.
  It comes with an isomorphism of torsion subgroups whose underlying
  values are given by the same formula.

Here $P_s$ denotes the coinvariants for $s$. The torsion subgroup models
the finite-field cohomological side of the comparison. The statement
uses the quotient of points and makes no assertion about representability
of a Picard functor or the cup-product sign.
