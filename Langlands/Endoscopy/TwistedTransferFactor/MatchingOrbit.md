# Invariance of the twisted matching locus

`MatchingOrbitStatement` asserts that the matching condition on regular points is preserved under geometric twisted conjugacy on both sides and auxiliary central translation. For rational twisted conjugation on the source the equivalence of membership holds on all rational points. The strong regularity condition defining an auxiliary row is itself invariant, including for rows with no rational match.

## Chart and support

Let $N$ be [norm data](../SimultaneousTransfer/GeometricNorm.md) for twists $\alpha$ on $G$ and $\theta$ on $H$ over a field $F$, and $E$ an [auxiliary extension](../SimultaneousTransfer/Auxiliary.md) with twist $\varphi$ on $J$. Assume $G$ and $H$ affine over $F$. Geometric conjugacy means conjugacy over $\bar F$ using the indicated twist. For geometrically conjugate points $d,e$ of $H(F)$, the chart condition `Strong` is equivalent at $d$ and $e$. For geometrically conjugate $p,q$ in $G(F)$, `Related` at $(d,p)$ is equivalent to `Related` at $(e,q)$.

Now take regular $\gamma_1,\gamma'_1$ in $J(F)$ with $\gamma'_1$ geometrically conjugate to $c\gamma_1$, where $c$ comes from the central kernel of $E$. They belong simultaneously to the set of [rows](../SimultaneousTransfer/MatchingRows.md) defined by `Strong` on the projection. If $p,q$ as above are regular, $p$ belongs to the matching locus of $\gamma_1$ precisely when $q$ belongs to that of $\gamma'_1$. If $q=x^{-1}p\alpha(x)$ with $x\in G(F)$ this equivalence requires no regularity assumption. It therefore applies to extension by zero on the entire source. These statements concern support only. They impose no transformation law on the nonzero values of a factor.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §3.3 pp. 27–29 for the norm relation on classes and strong regularity, §5.1 pp. 51–52 for extension by zero and Lemmas 5.1.B–C.
