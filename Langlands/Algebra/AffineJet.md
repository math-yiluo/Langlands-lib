# Coefficient coordinates for affine jets

The namespace `Langlands.AffineJet` gives the affine case of the truncations in
Goresky, Kottwitz and MacPherson, *Codimensions of root valuation strata*,
§§5.1–5.2, p. 11, and §§10.1, 10.4–10.5, pp. 20–23 of the supplied preprint.
The application to the Chevalley base is Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §5.7, pp. 102–103. This module states the coordinate facts.

For a coefficient ring `k` and a coordinate type `J`, an arc is a tuple
`J → PowerSeries k`. Its `truncate N` records the coefficients of orders
$0,\ldots,N-1$ in each coordinate. These are the coordinates of the residue
modulo $X^N$. The function `lift` fills the higher terms with zeros, and
`project h` forgets terms of degrees at least $M$ for `h : M ≤ N`.
`Admissible N S` means that `S` is exactly the inverse image of its image
under `truncate N`. At the positive levels of §5.1 this is the cylinder
condition there. Level zero is also defined, with a single possible jet.

`TruncationStatement` states that `lift` is a right inverse to truncation and
that equality of truncations is equivalent to divisibility of every coordinate
difference by $X^N$. It also asserts the projection identity on arcs and that
an $M$-admissible set is $N$-admissible for $M\le N$, with $N$-jet image equal
to the full preimage of its $M$-jet image under projection.

Given polynomials `f : I → MvPolynomial J (PowerSeries k)`, `evalArc` evaluates
them on a tuple of series. For `jetPolynomials N f`, first map their coefficients
into series over the polynomial ring with variables indexed by `J × Fin N`.
Substitute the universal tuple whose coefficient of degree $r<N$ in coordinate
$j$ is the variable $(j,r)$ and whose remaining coefficients vanish. Read off
the output coefficients of degrees below $N$. `evalJet` evaluates these output
polynomials at the input jet.

`PolynomialTruncationStatement` says that evaluation on the input jet gives the
truncation of `evalArc`. It gives the same identity at every output coordinate
when evaluating over any commutative ring `K` via a ring homomorphism `k →+* K`,
with the coefficients of the original power series mapped along that homomorphism.
This explicit version of the induced polynomial map of §10 uses the fact that
products up to a given degree only involve coefficients up to that degree.
These coordinate statements allow arbitrary index types and commutative rings.
The affine spaces of finite type over a field arise for finite `I`, `J` and a
field `k`.
