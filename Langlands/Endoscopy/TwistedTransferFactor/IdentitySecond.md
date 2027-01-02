# Ordinary choices and the second twisted term

`IdentitySecondStatement` constructs [restricted root data](RestrictedRoots.md) from each admissible ordinary quasi-split choice at a strongly regular source point. It identifies the resulting twisted second term with the Langlands–Shelstad factor `deltaIIOf` for every system of χ-data on that root set. In particular the comparison applies to both the chosen characters and their inverses.

## Ordinary input

Use [Weil-type transfer data](../TransferFactor/WeilRelativeStatements.md) over a nonarchimedean local field $F$ with separable closure $K$. The [ordinary choice](../TransferFactor/Relative.md) supplies maximal tori, an admissible embedding $f:T_H\to T$, a point $\gamma_H$ in $T_H(F)$, $a$-data and the element $s_T$ of the dual of $T$. Write $R$ for the roots of $T$ in $G$ over $K$ and $R_H$ for the roots whose pullbacks by $f$ are roots of $H$. Form

$$z(\alpha)=\alpha(f(\gamma_H)),\qquad s(\alpha)=s_T(\alpha^\vee).$$

`IdentityRootConditions` states stability of $R$, the $a$-data condition, Galois invariance of $s$ on $R$, inversion under negation, the test $s(\alpha)=1\iff\alpha\in R_H$ on $R$, and $z(\alpha)\ne1$ on $R$. The assertion includes existence of these conditions. In particular it does not require the root test as an extra hypothesis.

## Comparison

For the identity action the norm of each root or coroot consists of one summand. The absolute root system is reduced, so `identityRoots` uses all of $R$ and sets every multipliable flag to false. In the four cases of the [twisted root argument](../SimultaneousTransfer/Bifactor.md) this leaves $1$ on $R_H$ and $(z(\alpha)-1)/a_\alpha$ elsewhere. The product takes one term per Galois orbit in $R$, with the characters restricted to the corresponding root fields. The theorem compares this product with the ordinary one over the orbits outside $R_H$, using the [ordinary specialization of the root product](../TransferFactor/MWRoot.md). The comparison is for the indicated root model. It does not assert that arbitrary twisted diagrams have already been identified with this choice.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.3 pp. 15–16 for restricted roots and §4.3 pp. 35–37 for the second factor.
- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §§1.3, 2.5 and 3.1–3.3 for endoscopic roots, auxiliary data and the ordinary second factor.
