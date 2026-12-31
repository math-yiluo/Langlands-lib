# Lifts to the intermediary from the Galois–Weyl action

`WeylIntermediaryStatement` gives the algebraic hypotheses on the torus in [IntermediaryStatement](Intermediary.md) from a dual splitting and the existence of Galois–Weyl twists. In particular the prescribed action is realizable in the extension. The formula exhibits lifts before any choice of χ-data.

Let $E\subset\mathrm{GL}_n(\mathbf C)\times W$ be a subgroup with dual splitting $(j,x,s)$ for a based root pairing with cocharacter group $Y$. Give $Y$ an action $\rho$ of a group $\Gamma$ and fix $q:W\to\Gamma$. Suppose that for every $w$ there is a Weyl element with Tits representative $m$ satisfying [`IsGaloisWeylTwist`](../TransferFactor/ChiEmbedding.md) for this action. Then $i(t)=(j(t),1)$ is injective with self-centralizing image in the kernel of the projection to $W$. Every such witness gives $(m s(w),w)\in E$ with
$$m s(w) j(t) (m s(w))^{-1}=j(t\circ\rho(q(w)^{-1})).$$
This is the realization of the contragredient action required for the intermediary. No continuity or multiplicativity of the chosen representatives is needed here.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 p. 44, surjectivity of the projection from the intermediary to the Weil group.
- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §§2.1 and 2.6, Tits representatives and the Weil action in the construction of an admissible embedding.
