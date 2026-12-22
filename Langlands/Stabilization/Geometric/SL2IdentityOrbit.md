# The diagonal torus in split SL₂

Take $G=SL_2$ over a number field $F$, trivial central data, and the
minimum Levi $M$ of determinant-one diagonal matrices. For the identity
pair $(M,G)$ the order in the denominator of the Weyl factor is the
order of the rational group
$$
 W=N_{SL_2(F)}(M(F))/M(F).
$$
`sl2DiagonalWeyl` forms this quotient with `sl2Diagonal` as the actual
subgroup of matrices.

`SplitIdentity.pair` gives the orbit data for the marked identity pair
in the rearrangement of Arthur, *A stable trace formula I. General
expansions*, Lemma 10.2, pp. 133–135, with the notation of *On the
transfer of distributions. Weighted orbital integrals*, pp. 91–94.
The torus is fixed by its normalizer. The identity datum of the torus
and the identity extension are fixed by the relative Weyl group.
These fixed labels are each represented by a one-point space. The
relative Weyl group is all of $W$, since the internal Weyl group of a
torus is trivial. In particular the extension stabilizer is still $W$.
For the identity pair both fixed-centre quotients are trivial and the
kernel ratio is one, as each group is compared with itself. These
identity normalizations are built into the model.

`SL2IdentityOrbitStatement` computes the actual Weyl order and both
multiplicities for this model. Each description has one label, and
the three endoscopic coefficients are one. The term with value $z$
therefore enters with weight $1/2$ and the same contribution is
removed on omitting the identity extension. Here $z$ can include the
sum of the torus coefficients times the local terms. The factor belongs
to the ambient expansion, leaving the individual torus coefficients
unchanged. This is the identity orbit calculation, without any
classification of the other data or evaluation of weighted integrals.
