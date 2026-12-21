# Z-pair homomorphisms for matrix endoscopic data

`Langlands.Endoscopy.TwistedTransferFactor.ZPairMatrixStatement` asserts that every z-pair homomorphism for the specified matrix realization is a closed embedding. It also asserts existence given compatible pinning and splitting data and a surjectivity hypothesis on first cohomology of the auxiliary torus.

## Realization and z-pair

Fix an `EndoscopicDatum` $D$ with subgroup $\mathcal H$ in the twisted matrix L-group, a field $F$ with separable closure $E$, a z-extension $1\to Z\to H_1\xrightarrow{p}H\to 1$ and a target matrix L-group $J$. Write $K$ and $K_1$ for the kernels of the Weil projections on $\mathcal H$ and $J$. In the dual realization they represent $\widehat H$ and $\widehat H_1$. Write $D(M)$ for the complex characters of an abelian group $M$ with the evaluation topology. Put $A=\pi_1(H_1)$ and $B=\pi_1(H)$ over $E$.

`ZPair.DualRealization` specifies a closed embedding $i:K\to J$ into $K_1$ and closed embeddings $b:D(B)\to K$, $j:D(A)\to J$ onto the full centres of $K$ and $K_1$. It requires $jD(p_*)=ib$, $K_1=j(D(A))i(K)$ and a continuous homomorphic section $s$ of the target projection. For these data, `ZPair.Hom` is a continuous homomorphism $\xi:\mathcal H\to J$ over the Weil group extending $i$. The closed embedding conclusion uses no splitting-field hypothesis.

## Existence under splitting and cohomology hypotheses

Assume a subgroup $P\le\mathcal H$ projects by a quotient map onto $W$ and its conjugation action on $K$ agrees under $i$ with conjugation by $s$ at the same Weil element. This is the property of the pinning subgroup used here. Let $\sigma:W\to\Gamma$ be a continuous surjection to a finite discrete group through which the conjugation action of $s$ on $j(D(A))$ factors by a specified continuous action on $D(A)$.

`ZPair.SplittingTorus` gives an embedded, self-centralizing torus $T=D(M)$ in the ambient dual group for a finite free $M$, and a surjection $M\to B$ inducing $b$ in matrix coordinates. For $w\in\ker\sigma$ the element $(1,w)$ belongs to the ambient L-group and every element of $P$ over $w$ centralizes $T$ in matrix coordinates. These conditions allow the matrix coordinate on that subgroup to be evaluated in $T$ and then mapped into $D(A)$.

The last hypothesis is `InducedCentre.HasLift` for $D(A)$, the surjectivity on continuous first cohomology for the quotient of the coinduced group by its copy of $D(A)$. This formulation isolates the matrix construction. It assumes the stated dual realizations, the finite splitting data and the cohomological input. It does not assert their existence for arbitrary matrix subgroups.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.2 pp. 21–23, Lemma 2.2.A and definition of a z-pair. The formulation with a coinduced torus and a direct map on the subgroup over a splitting field is derived from the matrix and lattice descriptions.
