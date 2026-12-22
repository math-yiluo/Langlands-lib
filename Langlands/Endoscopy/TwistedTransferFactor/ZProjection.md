# Projection to the dual torus of a central kernel

`ZProjectionStatement` gives the unique projection from the dual group of a z-extension onto the dual of its kernel, for a compatible matrix realization in which the upstairs dual group is closed. It is an open quotient homomorphism with kernel the image of the downstairs dual group.

## The map

Let $Z_1\to H_1\to H$ be a z-extension over $F$ and $E$ a separable closure. Use the dual groups specified by [DualRealization](ZPairMatrix.md) over a common topological group $W$. In particular the dual of $H$ is the kernel in the endoscopic extension and $i$ embeds it in $\widehat H_1$. The matrix model imposes connectedness on $\widehat H_1$. The statement also requires that it be a closed subset of the ambient complex general linear group, as it is for a closed algebraic realization.

`ZPair.Central E z` is $\pi_1(Z_1)$, the cocharacter lattice of the torus. Its complex points in the sense of [CentreLattice.Points](ZCentreLattice.md) form $\widehat Z_1$. Write $j$ for the realization of the new centre and $r$ for restriction along $\pi_1(Z_1)\to\pi_1(H_1)$. By definition `ZPair.IsProjection` requires

$$
  \pi(j(x)i(h)) = r(x).
$$

All elements have such a factorization. The condition prescribes a homomorphism independently of the factorization by [exactness on the centres](ZCentreExact.md). `ZPair.project` selects a homomorphism by this condition. The statement certifies the selection, uniqueness, openness, the quotient topology and the kernel formula. In particular this constructs the dual-group part of the last arrow in $W_F\to\mathcal H\to{}^LH_1\to{}^LZ_1$ used to define the auxiliary character. It makes no claim about the existence of the matrix realization or the character correspondence.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.2 pp. 21–23, inclusion of the dual group and parameter of the auxiliary character. The explicit topological quotient formulation follows from the matrix realization and the dual exact sequence.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§5.3–5.4 p. 14, the common parameter $b$.
