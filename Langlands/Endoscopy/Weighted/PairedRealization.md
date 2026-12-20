# Realizing paired splitting in fixed flats

This module supplies the geometric input to the comparison of coefficients
in C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Lemma 17.18, pp. 180–181. It uses the common rational
quotient of `CorootOrbit` and the metric convention of `PairedLocal`.

For a paired interval with bottom $M$, the first integral cocharacter
lattice maps into the common space through
$$
Y_{1,\mathbf Q}\xrightarrow{\psi_*}Y_{2,\mathbf Q}
\longrightarrow Y_{2,\mathbf Q}/N_{2,M}.
$$
Here $N_{2,M}$ is spanned by the Galois differences and the second Levi
coroots. `PairedInterval.kernel` identifies the kernel of this composite
with the rational span of the first integral center relations at $M$.
The coroot spans match because the sets of rational lines agree. The
Galois differences match by equivariance, surjectivity of $\psi_*$ and
tensor induction on rational cocharacters. This argument concerns the
rational kernel. The integral kernel inside the relations for a larger
Levi is handled separately by `CorootImagesProof`.

Given an invariant frame for the first datum and Levi spaces whose flats
are its fixed flats, `flatQuotient` combines the kernel formula with
`InvariantFrame.relation_space`. Then `realization` projects onto the
bottom fixed flat. Its `complements` theorem supplies integral
complementarity wherever the real determinant is nonzero.

With the second flats in the transported frame, `compare_fixed` uses
`pairedWeightSpaces` to identify the two sets of flats in the same real
space and applies `PairedInterval.compare`. Writing $c(H)$ for
`pairedScalar M (I.pair H)`, the resulting identity is
$$
e_1(L,U,W)c(U)c(W)=c(L)e_2(L,U,W).
$$
It includes the zero terms. The paired interval still requires compatible
coroot bases for inclusions from the bottom. No additional complementarity
assumption or second invariant metric is needed.
