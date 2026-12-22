# Multiplicities at finite level

Let $\rho$ be a strongly continuous unitary action of the adelic group
on a complex Hilbert space $E$. Fix an irreducible closed subrepresentation
$P$ with a chosen unit vector $p$. Its multiplicity space consists of
the values $Tp$ of bounded intertwiners $T:P\to E$.

`CountedDiscreteSpectrum.finiteDimensional_multiplicity` proves that this
space is finite-dimensional, given a `CountedDiscreteSpectrum` for $\rho$.
For the regular action in `HeckeDiscrete`, `finiteDimensional_multSpace`
applies this to every isotypic part. The inclusion $P\hookrightarrow E$
takes $p$ to a unit vector, so the multiplicity space is nonzero.
Consequently `HeckeDiscrete.mult_pos` gives a positive natural number for
the coefficient `mult` in the character expansion of `HeckeMultiplicityStatement`.
These conclusions use the finite-dimensional blocks and completeness
in the spectral hypothesis. They do not require its polynomial estimate.

## The embedding

The construction `FixedSpectrum.multiplicityEmbedding` is derived from
`L2Factorization.lift` and `L2Factorization.evalIsometry`. For a given
level $K$, take a unit vector $y$ in $P$ belonging to a spectral block
of eigenvalue $s$. The map sends $Tp$ to $Ty$. The two cited isometries
recover the unique intertwiner from its value at $p$ and then evaluate it
at $y$.

The image lies in the same block. Indeed $Ty$ belongs to the isotypic
part of $P$, hence to the discrete part, and is fixed by $K$. For any
$v\in E$, unitarity and equivariance give

$$
\langle Ty,\rho(g)v\rangle
=\langle T\rho_P(g^{-1})y,v\rangle
=\langle y,\rho(g)T^*v\rangle ,
$$

where $T^*v$ is viewed in $E$ via the inclusion of $P$.
Thus smoothness of the matrix coefficient and its elliptic equation
transfer with the same scalar, as proved in `SmoothEigenrow.intertwiner`.

## Detecting a block

Restrict $\rho$ on $P$ to the finite adeles.
`UnitaryOccurrence.exists_fixedSpace_ne_bot` and the compact open
neighbourhood basis supply a nonzero vector fixed by a compact open
subgroup. Use the spectral resolution at its image $K$ in the adelic
group. In the Hilbert basis of $P$ from `FixedSpectrum.exists_basis`,
some coefficient of the fixed vector is nonzero. That basis vector
cannot be orthogonal to all fixed vectors. It therefore belongs to a
block of nonzero eigenvalue and can serve as $y$. The embedding into
this finite-dimensional block proves the claim.
