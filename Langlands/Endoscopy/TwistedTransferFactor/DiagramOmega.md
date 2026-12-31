# The twisting character on the connected twisted centralizer

`DiagramOmegaStatement` gives the conclusion of KS Lemma 4.4.C for a [matching diagram](GeometricTerms.md) over a nonarchimedean local field of characteristic zero with a dual chart and a centre chart satisfying `ChartAction` and `CentreCompatible`. The restricted central parameter is an explicit coboundary. Given a torus correspondence, in both the prime and renormalized conventions the twisting character is trivial on the rational points of the identity component of the twisted centralizer.

Let $I$ present the connected centralizer via the isomorphism in the diagram. Write $i:I\to G$ for `Diagram.inclusion` over the field and $j:I_{\bar F}\to T$ for the geometric map to the pinned torus. The [normalizer action](DiagramFixed.md) describes the Weil action in these coordinates. `CentreCompatible` requires agreement of the two restrictions of a dual central point. If $z$ in the dual centre and $t$ in the dual torus have the same matrix image, then
$$z(\pi_1(i)(q y))=t(j_*y)\qquad (y\in X_*(I)),$$
where $q:X_*(I)\to\pi_1(I)$ is the canonical torus comparison. This uses the full algebraic fundamental group.

There is a unique dual point $d$ with $d(q y)=s(j_*y)^{-1}$ realizing the following formula. For every parameter $c$ representing the datum's central cocycle in the centre chart, its restriction by $i$ equals $w\mapsto (w d)d^{-1}$. The coordinate $s$ is that of the [dual chart](DualChart.md). The character conclusion uses [the correspondence restricted to tori](../TransferFactor/ToralRelativeStatements.md). In either normalization, every [twisting character](Omega.md) paired with the original parameter $a$ restricts to the identity character along the inclusion of the actual identity component. This assertion leaves the other components unrestricted.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 (4.4.2) and pp. 45–46, Lemma 4.4.C and its proof. The two compatibility hypotheses make the use of the diagram and the dual restriction explicit.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§5.3–5.4 p. 14 for the two conventions. Inversion preserves triviality.
