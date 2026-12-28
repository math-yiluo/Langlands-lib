# The norm characters on the quotient torus

`NormQuotientStatement` asserts that the orbit sums of a twisted splitting frame descend along any [norm projection](NormProjection.md) to characters of the quotient torus. It specifies their pullbacks, values, Galois and sign laws, and signed injections for the unscaled and two scaled systems on the indivisible restricted roots.

Let $K$ be a separable closure of $F$, $X$ a twisted splitting frame with torus automorphism $\theta$, and $p:T\to U$ a norm projection. Write $S=\ker(\theta-1)$ for the full fixed subgroup scheme of $T$, including all components. For every $x\in X^*(S_K)$ the assertion supplies a character $N(x)$ of $U_K$ whose pullback is the sum of the absolute roots restricting to $x$ on $S_K$. An empty fibre gives the zero character. Its value on `normPoint`, the image $p_K(t)$ of any geometric torus point, is `X.normValue t x`. The function $N$ respects Galois action and negation.

For $t$ rational modulo the twist and a dual point $s$ satisfying `GaloisModuloTwist`, take $D=X.\mathrm{rootValues}(t,s)$. On the indivisible roots of $D$, the functions $N$, `scaledRoot N D.gScale` and `scaledRoot N D.hScale` satisfy the [signed index conditions](NormIndices.md) with multiplicities $1$, `gScale` and `hScale`, respectively. The last image is also the image, with `gScale`, of **all** restricted roots satisfying `ComesFromH`. In particular the alternative description includes divisible roots.

The descent uses the invariance of [root sums](RootEvaluation.md) and injectivity of pullback. This gives the character systems on a common ground-field quotient for the change of χ-data in KS (4.6.3). Identifying them with roots of particular reductive groups requires further structure.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.3 p. 16 (1.3.7)–(1.3.10) and §4.6 pp. 48–49 for the two systems and change (4.6.3).
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §3.4 pp. 7–8, criterion for coming from H and types R1, R2 and R3.
- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§3.2–3.3 pp. 26–27, abstract norm and the torus quotient before (3.3.1).
