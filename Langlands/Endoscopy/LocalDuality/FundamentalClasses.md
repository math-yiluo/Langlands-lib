# Torsion coinvariants for reductive groups

For a connected reductive group $G$ over $F$ and a separable closure $K$,
write $\Gamma=\operatorname{Gal}(K/F)$. The target `ReductiveClasses` is
$$
   (\pi_1(G)_\Gamma)_{\mathrm{tors}}
$$
in multiplicative notation. The algebraic fundamental group here is the
integral quotient of the geometric cocharacter lattice by the image from the
simply connected cover of the derived group, using
`GroupScheme.AlgebraicFundamentalGroup.chosenChoice`. In particular it can
have torsion even before forming coinvariants. `torsionMap` restricts the map
on coinvariants of an intertwining map, since an integer annihilating a
class also annihilates its image. `reductiveClassesMap` applies this to the
Galois-equivariant `fundamentalGroupMap` of a homomorphism.

For a torus $T$, `wholeTorusChoice` uses the identity inclusion of $T$ as a
maximal torus, keeping the derived cover from the chosen presentation.
`torusToFundamental` maps $X_*(T_K)$ to $\pi_1(T)$ by the projection for
this presentation followed by the canonical comparison to the chosen one.
`torusToReductive` takes torsion in coinvariants of this map.

`TorusFundamentalStatement` asserts that both comparison maps are bijective.
It also specifies the composite of `torusToFundamental` with the map on
fundamental groups for $T\xrightarrow{f} A\hookrightarrow G$, where $A$ is
the maximal torus of **any** presentation of $G$. On a cocharacter $\nu$ it
is the class of $f_K\circ\nu$ in that presentation, transported by canonical
comparison to the chosen one.

This is the lattice calculation underlying the maximal-torus diagram in
Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Theorem 1.2,
(1.2.2), p. 368. The local theorem there assumes characteristic zero. The
calculation stated here concerns arbitrary fields. Its basis is that a torus
has trivial derived group, together with the factorization and comparison laws
of `AlgebraicFundamentalGroup.algebraicFundamentalGroupMap`. It addresses the
maps of integral modules and does not assert a local cohomology isomorphism.
