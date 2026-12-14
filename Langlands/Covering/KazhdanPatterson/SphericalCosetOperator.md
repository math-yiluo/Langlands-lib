# Spherical operators at fixed central character

Let $K$ be compact open in $G$, let $\zeta:C\to G$ have central image,
and suppose $\rho(\zeta(c))=\chi(c)\,\mathrm{id}$ on a complex representation $V$.
For a spherical function $\phi$ with reciprocal transformation law as in
`IsSphericalHeckeFunction`, `sphericalCosetOperator` acts on $V^K$ by

$$
Y(\phi)v=\sum_{x\in G/(K\zeta(C))}\phi(x)\rho(x)v.
$$

The sum has finite support by compactness and openness. Applying an arbitrary
linear functional after translation by $g$ identifies the resulting matrix
coefficient with `sphericalHeckeAction` on the coefficient of $v$. Right
invariance of this action gives membership in $V^K$. The composition formula
`sphericalHeckeAction_convolution` then gives
$Y(\phi\star\psi)=Y(\phi)Y(\psi)$ by separation by linear functionals.

## Separation and cyclicity

Suppose $f$ is right spherical for $\chi$ and left $K$-invariant. If $f(a)\ne0$,
take $\phi$ equal to the reciprocal of $f$ on $Ka\zeta(C)K$, zero elsewhere.
It is spherical with the required reciprocal central character. Pairing with $f$
at the identity gives the cardinality of the support of $\phi$ on the quotient,
which is finite and nonempty. This proves `eq_zero_of_sphericalHeckeAction_one`
by contraposition.

Now suppose $\rho$ is irreducible and $P:V\to V^K$ is a $K$-invariant retraction.
If the vectors $Y(\phi)v$ for a nonzero $v\in V^K$ span a proper subspace of
$V^K$, take a nonzero linear functional $L$ on $V^K$ annihilating the span.
The preceding separation applied to $f(g)=L(P(\rho(g)v))$ forces $f=0$.
The orbit of $v$ spans $V$ by irreducibility, so $LP=0$, contradicting the
choice of $L$. This proves `span_sphericalCosetOperator_eq_top`.

## Fixed line

When the fixed space is finite-dimensional and nonzero and the indicated
spherical convolution is commutative, each operator has an eigenvector whose
translates under all the operators have the same eigenvalue. By cyclicity the
operator is scalar. Applying cyclicity once more shows that the fixed space
is a line. For an admissible representation of a locally compact Hausdorff
nonarchimedean group, `finrank_fixedVectors_of_sphericalConvolution_comm_of_admissible`
uses the normalized subgroup average as the invariant retraction.

This argument adapts the commuting-operator method of
`Langlands.Hecke.finrank_fixedVectors_eq_one_of_corner_comm` to the particular
central character used in the KP spherical transfer. Commutativity is required
only in that central character, and the action uses finite coset sums modulo
the central image.
