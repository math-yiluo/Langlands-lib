# The χ-data multiplier on the norm quotient of a splitting frame

`FrameMultiplierStatement` asserts existence of a norm projection for a twisted splitting frame and gives the [pairing formula for the change of the second factor](NormMultiplier.md) on every such projection. It supplies the norm characters, the rational point and common orbit choices from the frame and the given representatives, under density of the Weil projection and the torus correspondence hypothesis.

Work over a characteristic zero field $F$ with separable closure $K$. Let $q:W\to\operatorname{Gal}(K/F)$ have dense image for the Krull topology. Assume `Toral.IsTorusCorrespondence` for $q$, the reciprocity maps and the family of pairings. Take a twisted splitting frame $X$ with torus $T$ and twist $\theta$. For any [norm projection](NormProjection.md) $p:T\to U$, the assertion supplies a function $N$ on the geometric characters of the full fixed subgroup scheme $\ker(\theta-1)$, with values in $X^*(U_K)$. Pullback of $N(x)$ is the sum of the absolute roots restricting to $x$.

For every $t$ rational modulo the twist, $p_K(t)$ descends to a unique $y\in U(F)$. Take any dual point $s$ satisfying `GaloisModuloTwist`, and let $D=X.\mathrm{rootValues}(t,s)$. Then $N$ and its two scaled versions satisfy the three [signed index conditions](NormQuotient.md) on the indivisible restricted roots. If $D$ is regular and $A$ is a family of a-data on the full restricted root set, there are Langlands–Shelstad choices on the indivisible roots for which `D.PairedChange` holds at $y$. In particular the quotient $g/h$ of scaled cochain products pairs at $y$ by the new second factor divided by the old one, and $h/g$ gives the reciprocal, for every pair of `ChiForms`.

Density applies to the characters of $U$, which is a torus even when the fixed subgroup of $T$ is disconnected. Injectivity on the indivisible roots transfers the resulting orbit comparison to the indexing set. This is a calculation for a given frame and torus correspondence. Interpreting the products as changes of admissible embeddings requires the corresponding dual group data.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§3.2–3.3 pp. 26–27 for the abstract norm, §4.3 pp. 35–37 for the second factor and §4.6 pp. 48–49 for change (4.6.3).
- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §§2.5–2.6 for the cochain products and §3.5, proof of Lemma 3.5.A for their pairing.
