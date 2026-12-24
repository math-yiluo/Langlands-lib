# Component index in a finite-field model of the local Picard group

`PicardModelIndexStatement` concerns the local Picard lattice of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.4, Proposition 3.4.1
(p. 43). It supplies a finite-index condition used in comparing that
lattice to one in a group scheme over the finite field.

Fix a Springer comparison in good characteristic and a generically
regular parameter over the algebraic closure $K$ of the finite field
$k$. Let $J$ be a commutative group scheme locally of finite type over
$k$. Assume a homomorphism from the geometric Picard functor to the
points of $J_K$ on each reduced $K$-algebra, natural for maps of these
algebras and surjective on $K$-points. Use the coefficient equivalence
to regard $J_K(K)$ as $J(K)$.

For any presentation of the Picard functor and any lift of its component
group modulo torsion, the resulting lattice image in the geometric
component group of $J$ has finite index.

This is a consequence of `PicardSequenceStatement`. Modulo translations
by the lift, a sequence of Picard points comes from a single point over
the reduced product ring $K^{\mathbb N}$. Its image in $J_K$ meets only
finitely many connected components by quasi-compactness of the spectrum
and openness of the components. Hence a sequence in the quotient by the
lattice image cannot have infinitely many distinct values.
