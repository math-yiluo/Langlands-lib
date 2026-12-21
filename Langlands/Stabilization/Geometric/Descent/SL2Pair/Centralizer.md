# The norm-one model for the quarter-turn centralizer

This specialization of the centralizers in J. Arthur, *A stable trace
formula II. Global descent formulas*, §1, pp. 11–13 and §2, p. 25,
(2.8)–(2.9), uses the identity central quotient of
$G=\mathrm{SL}_2\times\mathrm{SL}_2$. The coordinates come from
`Langlands.Endoscopy.EllipticSL2.Scheme`.

For a commutative ring $R$, write $T(R)$ for the norm-one units in
$R[i]=R[X]/(X^2+1)$. The model is $M=T\times\mathrm{SL}_2$, with map
\[
 j(a+bi,y)=\left(\begin{pmatrix}a&b\\-b&a\end{pmatrix},y\right).
\]
This description makes sense even at residue characteristic two. The
term torus is used for the generic fibre over $\mathbb Q$.
`imaginaryUnit` is $i$ with norm one. Substitution in the displayed
matrix proves `embed_imaginaryUnit`. Applying the multiplicative matrix
coordinate equivalence proves `c_eq_rationalSection`, identifying the
first component of $c$ from `SL2Pair.Jordan` with the section attached
to $i$. The point `modelShear` is the pair consisting of the identity
and the upper transvection of parameter one. Projecting to the two factors
proves `modelι_shear`, which identifies its image under $j$ with $u$.

## Centralizer statement

`CentralizerStatement` asserts that over each commutative ring in the
small universe the pairs commuting with $(\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right),1)$
are exactly the pairs $j(a+bi,y)$, with unique preimage. Over
$\mathbb Q$ it asserts connected reductivity of $G$ and $M$, representation
of the full point centralizer by $j$, and triviality of every central
rational cocharacter of $M$. The latter is the cocharacter condition used
to check ellipticity.

For the chosen full centralizer $C$ in `Descent.Components`, the statement
also requires connected reductivity of $C$ and isomorphisms over $G$ from
both $C^\circ$ and its inverse image under the identity quotient to $M$.
Finally, it requires separately
\[
 |C(\mathbb Q)/C^\circ(\mathbb Q)|=1,\qquad
 |(C/C^\circ)(\mathbb Q)|=1.
\]
These are the two component orders for this centralizer. No orbital
measure is fixed by these algebraic identifications.
