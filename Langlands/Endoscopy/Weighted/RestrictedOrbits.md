# Local representatives for adelic Frobenius orbits

`LocalOrbits` describes local data at fixed integral level $K_i=L_i^{F_i}$.
There is an injective homomorphism $e_i:J_i\to G_i$ with commutative source,
and a $J_i$-invariant test on $G_i/K_i$, such as an integrality test on an
adjoint translate. The representatives $x_{ic}$ pass this test and have
defect $e_i(a_{ic})$. The list covers all cosets passing the test with defect
in the image of $e_i$, and distinct labels give disjoint orbits.
`OrbitFamily` requires that at almost all places the chosen representative
is in $L_i/K_i$ whenever its orbit meets $L_i/K_i$. This condition concerns
integrality of a **group representative**, separately from the test.

Use $e_i^{-1}(L_i)$ for the restricted product $J$ of the centralizers. Take
tuples $c$ of labels with $x_{ic_i}$ integral at almost all places.
`rep` glues the representatives by `RestrictedCosets`. Their parameters
$a_{ic_i}$ form an element $a_c\in J$ since the tuple maps to the adelic
defect of the glued coset. Local disjointness gives adelic disjointness and
`fixes_iff` tests stabilizer membership at every coordinate.

For coverage, localize any adelic coset $x$ passing the tests with defect in
$e(J)$ and choose local expressions $x_i=e_i(t_i)x_{ic_i}$. For almost all
$i$ the coset $x_i$ is integral, so the normalization of the list gives an
integral $x_{ic_i}$. As $K_i\le L_i$, this implies $e_i(t_i)\in L_i$.
Thus $c$ belongs to the indicated restricted set of labels and the local
translators assemble to $t\in J$.

Given a `FrobeniusCentralizer` on $J$ making $e$ equivariant, write $R$ for
its principal subgroup and $\partial t=t/F(t)$. `Index` retains the tuples
with $a_c/j\in R\,\partial J$. Indeed the translated representative has
parameter $\partial t\,a_c$ by `Cosets.fix_translate`. Injectivity makes
this parameter unique, so matching of $x$ forces the test on $a_c$.
`truncation` supplies the resulting orbit list to `FrobeniusTruncation` for
any surjective degree map with the prescribed fibres and any truncation
whose effect on translates is given by a degree shift test. These last
tests and the local lists are inputs to the construction.
