# Descent of a fixed flag over a regular element

Let $k\to K$ be a field extension. Let $G$ be a split pinned affine group
over $k$ in `GoodCharacteristic` and $B$ its positive Borel. Take an
embedding $i:R\to\Omega$ of algebraically closed extensions of $K$ and a
regular Lie element $x$ over $R$. `ClassicalFlagDescentStatement` says
that if $z\in G(\Omega)$ satisfies
$$
\operatorname{Ad}(z^{-1})i(x)\in\operatorname{Lie}(B)(\Omega),
$$
there exists $t\in G(R)$ with
$\operatorname{Ad}(t^{-1})x\in\operatorname{Lie}(B)(R)$ and
$i(t)^{-1}z\in B(\Omega)$. The group action is any scheme action
representing the adjoint action. `residueTest` and `residueMap` keep the
coefficient fields over $k$ through $K$.

This is a field-of-definition consequence of the geometric finiteness
used in Ngô, *Le lemme fondamental pour les algèbres de Lie*, proof of
Proposition 3.7.1 on p. 47. Apply the finite cover of classical flags
over the regular locus after extending the pinning to $R$. The closed
incidence and coset conditions in `SpringerFlagInfinitudeStatement`
then rule out any new fixed coset over $\Omega$. The tangent condition
is preserved by the action of $B$ and reflects through field extension.
These are the residue conditions for lifting an affine flag above a
regular Springer lattice.
