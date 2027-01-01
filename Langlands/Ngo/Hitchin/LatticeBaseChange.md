# Base change of the two local quotients

The first quotient in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), Proposition 4.15.1, p. 85, uses a lattice
acting freely on the local Springer factor. The construction here transfers
the relation of that quotient from a finite field to an arbitrary new base,
in particular to the algebraic closure used in the product formula.

Over a scheme $S$, `DiscProduct.OrbitReduction` records actions of $G$ on $X$
and $Q$ on $Y$, an étale surjective group homomorphism $q:G\to Q$, and
an equivariant étale surjection $r:X\to Y$. It requires the following
kernel condition. On every test scheme $U$ the kernel of $q(U)$ preserves
$r(U)$, and for any $x,z\in X(U)$ with the same image there is a unique
$g\in\ker q(U)$ carrying $x$ to $z$. Étale surjectivity of the two maps
does not imply surjectivity on the sections of every test.

`LatticeReduction.toOrbitReduction` gives this data for a simultaneous
represented lattice quotient over a finite field. Assume $G$ and $X$ are
locally of finite type and geometric stabilizers are quasi-compact. The
group projection has the required geometry by `projection_geometry`.
The equivariance identity is `reduce_act`. The argument of
`Counting.LatticeTransitionProof` with `Counting.latticeOrbit` gives the
kernel condition and the geometry of the space projection using the
freeness of the lattice and its identification with the kernel.

`OrbitReduction.pull` pulls both actions and both maps back along $T\to S$.
Étaleness and surjectivity follow by base change. For each scheme $U$ over
$T$, the pullback adjunction identifies its points of the new spaces with
points of the old spaces on $U$ viewed over $S$. On the groups this is a
multiplicative equivalence. Naturality identifies the two projections,
including their kernels, and `Lie.pullAction_apply` identifies the actions.
The original unique transporter therefore gives a unique transporter on
the new test. This argument needs no reducedness or flatness of $T$ or $U$.
