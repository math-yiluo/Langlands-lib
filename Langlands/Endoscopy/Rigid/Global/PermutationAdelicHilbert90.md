# Invariant representatives for adelic first hypercohomology

At a finite level $i$, write $B=\bar F\otimes_F\mathbb A_F$ and let
$T\to U$ be the two-term resolution in `AdelicResolution`. Its first
character lattice $Y=\mathbb Z[M_i]$ has the characters $m\in M_i$ as
permutation basis. The second character lattice $X$ is the kernel of
$Y\to M_i$. As in the degree-one comparison of Kaletha, *Global rigid inner
forms and multiplicities of discrete automorphic representations*, §3.5,
we use continuous Galois cochains with discrete coefficients at this level.

`LevelFirst.fixedU` is the group of Galois-fixed points in $U(B)$.
`LevelFirst.ofFixedU` sends $u$ to the class of $(1,u)$ in `adelicH`.
`ofFixedU_surjective` proves that this map is surjective.

## Proof

Let $t$ be a continuous crossed homomorphism into $T(B)$. For each $m$,
transport a unit $a$ over $m$ to a unit over $gm$ by the formula
$$
 B_g(m,a)=g(a)/t(g)([gm]).
$$
The cocycle identity gives $B_{gh}(m,a)=B_g(hm,B_h(m,a))$. On the
stabilizer of $m$, the evaluation $g\mapsto t(g)([m])$ is a crossed
homomorphism into $B^\times$. The intersection of the level subgroup and
$t^{-1}(1)$ is an open neighborhood of the identity in that stabilizer.
`GeometricAdeles.exists_unit_coboundary` therefore gives a unit fixed by
this transport on the stabilizer.

`exists_orbit_section` chooses one representative in each orbit and
transports a stabilizer-fixed element to every point of that orbit.
Two transports with the same destination differ on the right by a
stabilizer element, so both yield the same value. Extend the resulting
assignment $m\mapsto b_m$ multiplicatively to $a\in T(B)$. The transport
identity evaluated on generators gives $t(g)=g(a)/a$, proving
`exists_adelicT_coboundary`.

Finally divide any total cocycle $(t,u)$ by the boundary of $a$. Its first
component becomes trivial. The cocycle equation for its second component
then says exactly that this point is Galois-fixed, as required.
