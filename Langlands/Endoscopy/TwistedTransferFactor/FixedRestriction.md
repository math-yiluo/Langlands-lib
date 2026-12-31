# The twisting character on a fixed torus

`FixedRestrictionStatement` asserts that in compatible dual coordinates the twisting character restricts trivially along $I\xrightarrow{f}T\xrightarrow{j}G$ whenever $I,T$ are tori and $\beta\circ f=f$ for the automorphism $\beta$ of $T$. It gives an explicit coboundary on the dual of $I$ for the restricted conjugation parameter. The character assertion holds in both normalizations for the original twisting parameter.

Use a connected reductive group $G/F$, a separable closure $K/F$ and a map $\sigma:W\to\operatorname{Gal}(K/F)$. Take a [centre chart](Omega.md) $e$ identifying the dual centre of $G$ in the matrix realization. For the [original dual section](AuxiliaryComparison.md) assume [adapted coordinates](TwistDescent.md) $\theta,s$ and realizability of the intermediary. Write $k$ for the embedding of the original torus $C$ in the matrix L-group. The isomorphism $q:C\to\widehat T$ on complex points intertwines the Weil action with the action via $\sigma$ and $\theta$ with the dual of $\beta$. For a central point $t$, compatibility with $j$ means
$$
 k(q^{-1}(\widehat j(t)))=(e.j(t),1).
$$
Dual pullbacks here use the maps of algebraic fundamental groups.

For any cochain representing the endoscopic conjugation cocycle $a'$ under $e$, its restriction along $j\circ f$ is the boundary of $\widehat f(q(s)^{-1})$, with boundary $t\mapsto(w\mapsto w(t)t^{-1})$. Given a torus correspondence, every character corresponding under `Omega` to the original parameter $a$ is therefore trivial after precomposition with the map on rational points. This applies to the connected fixed torus when it is supplied with its inclusion. The statement does not construct the identification with the connected twisted centralizer or the compatible dual coordinates.

The correspondence hypothesis is [the torus version](../TransferFactor/ToralRelativeStatements.md), which requires `IsTorus` for each group scheme in the pairing, naturality and orbit laws.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 45–46, (4.4.2) and Lemma 4.4.C. The argument for the identity component works along any torus morphism fixed by the automorphism. The explicit boundary uses the convention of `CentralPairing`.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§5.3–5.4 p. 14 for the two character conventions. Inversion preserves triviality.
