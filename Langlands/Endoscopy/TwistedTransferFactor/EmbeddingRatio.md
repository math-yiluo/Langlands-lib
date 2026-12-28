# The comparison cocycle for the two scaled embeddings

`EmbeddingRatioStatement` compares two mapped representatives $g,h$ of the same Weil χ-data on signed scaled systems with common indexing data and orbit choices. They must map into the same group over $W$ with the same torus map. Given a `RatioTorus`, there is a unique $a:W\to B$ such that $h(w)=k(a(w))g(w)$. For any action on $B$ realized by conjugation by $g$, the section $h$ induces the same action, the smaller torus maps equivariantly into $B$, and $a$ is a cocycle. On changing the data, $a$ is multiplied by the image of the second orbit product divided by the first, up to the image of a coboundary.

Write $D=\operatorname{Hom}(Y,\mathbf C^\times)$ for the smaller dual torus. The ambient group has projection $\pi:A\to W$. The `RatioTorus` hypotheses give $i=k\circ\iota$ for $\iota:D\to B$ and an injection $k:B\to A$ of a commutative group. Its image lies in the kernel of $\pi$ and contains every element of the kernel centralizing $i(D)$. Conversely, the image centralizes $i(D)$ by commutativity. These are hypotheses on the realization of the tori.

For $z_1,z_2$ the `imageProduct` cochains of $\chi'/\chi$ for the two multiplicities, the new ratio satisfies
\[
 a'(w)=\iota\bigl((z_2/z_1)(w)\,w(t)t^{-1}\bigr)a(w)
\]
for a single $t\in D$. The intended order is the $G_1$ embedding first and the $H$ embedding second, giving the quotient with $H$ in the numerator in the comparison of Kottwitz and Shelstad. This statement concerns the comparison on one torus, before the simply connected lift and the pairing in the relative third factor. It leaves the construction of the two models, ambient maps and comparison torus from endoscopic data open.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 p. 40 for the equation defining the comparison cocycle and §4.6 pp. 48–49 for the quotient in change (4.6.3).
- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §2.6 (2.6.3) for change of the embeddings.
