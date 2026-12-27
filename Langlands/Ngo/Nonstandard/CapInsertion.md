# Inserting a lifted class in a derived action

A class of degree $-1$ in the acting object of the cap product in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§7.4.6–7.4.9, may
be represented by a morphism from the shifted unit. This module compares
the resulting action on cohomology with the action of that morphism
before taking cohomology. It treats an arbitrary shift and assumes a lift
is given.

Work under the hypotheses of `CapSingle` on the abelian tensor category
and its derived category. Fix $c:B\otimes A\to A$ and
$f:\mathbf{1}[a]\to B$, with $a+i=0$ and $i+j=n$. The map
`CapDerived.insert` pairs the degree-$i$ class of $f$ with $H^j(A)$ and
applies $H^n(c)$. The class uses the single object on the unit in degree
$i$ and the canonical `singleUnit` map.

`CapDerived.insert_eq` identifies this map, after precomposition with
$H^n(A[a])\simeq H^j(A)$, with $H^n$ of the composite

$$
 A[a] \longrightarrow (\mathbf{1}\otimes A)[a]
 \longrightarrow \mathbf{1}[a]\otimes A
 \xrightarrow{f\otimes 1} B\otimes A \xrightarrow{c} A.
$$

The proof first cancels the tensor shift isomorphism and the cohomology
shift isomorphism to apply the shifted unit calculation of `CapSingle`.
Naturality of the cohomology product then moves $f$ through the pairing.

`CapDerived.shift_adjoint` treats an arbitrary functor with a shift
sequence. After the same reindexing, the map of the transpose
$X\to Y[-a]$ agrees with the map of $X[a]\to Y$. The proof uses
compatibility with the sum of two opposite shifts and the inverse law
for the adjunction.
