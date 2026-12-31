# Normalization of the regular terms of a character germ

`Langlands.Endoscopy.Tempered.NormalizedKernelGermStatement` connects
`MatrixOrbitNormalizationStatement` to the regular slice calculation of
`MatrixKernelSlicesStatement`. It is an auxiliary result for the
coefficient comparison in AGIKMS, Appendix D.4, p. 189.

Suppose a topological group isomorphism $b$ and continuous linear
equivalence $L$ identify an action with conjugation on a matrix
subspace. In the matrix model assume an exponential chart, a nondegenerate
trace pairing $\beta$, the commutator operators and centralizer frames at
$X_r=Lx_r$. Suppose the regular terms of $D$ are convergent compatible
quotient orbital distributions at $x_r$ for the same group measure.

There are positive numbers $a_r$ such that the germ $D'$ with

$$
D'_r=a_rD_r,\qquad c'_{jr}=c_{jr}/a_r
$$

has the same regular summands on every test. All lower terms and all
dimensions stay unchanged. Each $D'_r$ remains a compatible quotient
orbital distribution with the same support. Square homogeneity of the
regular terms and the finite cone condition pass to the new germ.

In matrix coordinates the regular terms of $D'$ are orbital integrals of
weight-one terms $N_r$ at $X_r$ for the group measure pushed forward by
$b$. For each $r$ there is a compact open additive subgroup $M$ self-dual
modulo the centralizer for $\psi(\beta(z,[X_r,y]))$. The stabilizer frame
coefficient of $N_r$ is the self-dual volume of $M$ divided by the frame
Haar volume of its inverse image, as required for the slice calculation.
The theorem does not identify individual coefficients with Whittaker
multiplicities.
