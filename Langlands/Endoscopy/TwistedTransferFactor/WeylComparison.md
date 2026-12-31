# Normalizer lifts in the endoscopic and ambient dual groups

`WeylComparisonStatement` compares all lifts realizing the prescribed action on the small torus with one representative commuting with the twist. After conjugation by the [dual chart](DualChart.md) they differ from that representative by unique ambient torus elements and act on the entire ambient torus by the prescribed dual action.

For a norm chart with torus quotient $\xi:T\to T_H$, `DualChart.WeylActions` gives actions of $\Gamma$ on the two cocharacter lattices such that $\xi_*$ is equivariant. For a homomorphism $q:W\to\Gamma$, it requires dual splittings with [Galois–Weyl twists](WeylIntermediary.md) over every $w$ on both sides. The ambient representatives $m s(w)$ can be chosen to commute with the matrix twist. In the ambient dual group every element centralizing $j_G(\xi^*\widehat T_H)$ must lie in $j_G(\widehat T)$. This centralizer condition and the existence of the representatives are hypotheses.

For each $w$, an `IsLift` is a matrix $d$ such that $(d,w)$ belongs to the endoscopic extension and conjugation by $d$ acts on $j_H(\widehat T_H)$ via the dual action of $q(w)$. Such matrices exist. There is an ambient lift $(b,w)$ with $b$ commuting with the twist and acting on $j_G(\widehat T)$ by the dual action of $q(w)$. For every such $d$, writing $u=g d g^{-1}$ in the coordinates of the chart, there is a unique $v\in\widehat T$ satisfying $u=j_G(v)b$, and conjugation by $u$ gives the same action as $b$ on $j_G(\widehat T)$. Both dual actions use precomposition by the inverse lattice action.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 44–45, comparison of the actions on the endoscopic torus and the ambient torus and the torus factor used in (4.4.2).
- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §§2.1 and 2.6 for the normalization of the Weyl lifts and the induced Weil action.
