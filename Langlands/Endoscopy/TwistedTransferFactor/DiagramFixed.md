# The conjugation cocycle on the connected centralizer in a matching diagram

`DiagramFixedStatement` concerns a [matching diagram](GeometricTerms.md) over a nonarchimedean local field of characteristic zero. Its map $j$ from the geometric connected twisted centralizer into the pinned source torus is fixed by the pinned torus automorphism. Under the normalizer action hypothesis `ChartAction`, the central cocycle in dual torus coordinates restricts along $j$ to the coboundary of the inverse endoscopic coordinate.

Write $I$ for the connected centralizer in the diagram, $T$ for the pinned torus and $a$ for its automorphism. The first conclusion is the equality of geometric torus maps $a\circ j=j$. For a matrix endoscopic datum with [dual chart](DualChart.md) satisfying `ChartAction`, each Weil element $w$ admits a unique $c$ in the dual torus of $T$ mapping under $j_G$ to the datum's central cocycle at $w$ and satisfying
$$c(j_* y)=s(j_* y)/s(j_*(w^{-1}y))\qquad(y\in X_*(I)).$$
Here $s$ is the endoscopic coordinate of the chart and $w^{-1}$ acts through the Weil projection. For each Weil element $u$, `ChartAction` supplies a lift over $u^{-1}$ in the endoscopic extension. In the chart it factors as a torus element times a matrix commuting with the twist. Conjugation by the lift acts on restricted coordinates by precomposition with $u$. This requires no character pairing. The formula uses the full lattice of $I$, including cocharacters whose images might lie outside the span of the coroots. It is the cocycle calculation preceding restriction of the quasicharacter by local duality.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.2 pp. 32–33 (4.2.1), §4.4 (4.4.2) and pp. 45–46, proof of Lemma 4.4.C. Evaluating the conjugation equation on fixed cocharacters gives the displayed restriction in the coordinates of the diagram.
