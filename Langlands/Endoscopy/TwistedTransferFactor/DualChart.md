# Norm charts and the two dual tori

`DualChartStatement` asserts that the orbit sums of roots and coroots are fixed by the pinned automorphism. The root norm descends to the torus quotient of a geometric norm chart. With compatible matrix splittings, the dual torus of the endoscopic group centralizes the twisted endoscopic element and maps to the fixed torus of the dual twist. The dual root norm is independent of conjugation of the endoscopic element by the pinned dual torus.

## Coordinates

Let $N$ be a [geometric norm chart](../SimultaneousTransfer/GeometricNorm.md) over a field $K$. Its source and target pinnings have tori $T,T_H$. Write $A$ for the automorphism of $T$ from the pinned twist, and $\xi:T\to T_H$ for the chart quotient. Write $\widehat T=\operatorname{Hom}(X_*(T),\mathbb C^\times)$, and use precomposition with the cocharacter map for `pullDual`.

For a [matrix datum](../Data/Basic.md) $D$, `DualChart N D` supplies [dual splittings](../TransferFactor/ChiEmbedding.md) with torus embeddings $j_G,j_H$. It puts the two matrix tori and the twisted element in common coordinates by $g\in\widehat G$ with
$$gD.s g^{-1}=j_G(s)L.\mathrm{twist},\qquad g j_H(u)g^{-1}=j_G(\widehat\xi(u)).$$
Conjugation by $L.\mathrm{twist}$ on $j_G$ realizes precomposition by $A_*$. These are compatibility hypotheses on a chosen chart. The statement does not assert existence of such a chart or identify its Galois action.

## Norms

Sum the roots in the cycle of the root index $i$ under the pinned twist, counting each index once. The resulting character `orbitRoot` evaluates on $t\in T(K)$ to `rootNorm`. This value depends only on $\xi(t)$. In particular the choice of a lift of a *fixed* quotient point in the formula for $\Delta_{II}$ is immaterial. Dually `corootNorm` evaluates the sum of the coroots on $s$. Replacing $j_G(s)L.\mathrm{twist}$ by its conjugate under $j_G(v)$ leaves this value unchanged. This is the corresponding invariance of the dual root test in KS §4.3. No comparison across Weyl chambers is included.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§1.2–1.3 pp. 14–16 for the twist and root norms, §3.3 p. 27 for alignment of the dual tori in (3.3.1), §4.3 pp. 35–37 for their role in the root factors.
