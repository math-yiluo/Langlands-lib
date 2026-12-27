# The twisted second factor under a change of a-data

`SecondVariationStatement` computes the change of $\Delta_{II}$ in [the product on indivisible restricted roots](RestrictedRoots.md) when $a$ is replaced by $a'$ with fixed $\chi$-data. The multiplier is the product of the quadratic signs of $a'_x/a_x$ over the symmetric Galois orbits whose type flag is false and whose dual norm is $-1$.

The theorem applies over a Galois extension $K/F$ in the setting of `RestrictedRoots`. The character conditions are those of `IsChiDatum`. The construction `withAData` keeps the same root set, action, norms and type flags. The four branches of the KS argument remain nonzero since the only dependence on $a$ is through division by a unit.

In KS coordinates the false flag means type R1 and the true flag means type R2. Formula (4.3.3) can involve $a$ on type R2, but only for dual norm outside $\{1,-1\}$. A symmetric orbit has dual norm equal to its inverse, so that branch contributes no sign. Formula (4.3.4) has no $a$ in its argument. With the [norm test](OrbitSign.md) for the quadratic sign, the formula reads

$$
\Delta_{II}(a')=\Delta_{II}(a)
\prod_{\substack{O\text{ symmetric}\\ b(x)=\mathrm{false},\ s(x)=-1}}
\operatorname{sgn}_{F_x/F_{\pm x}}(a'_x/a_x),\qquad x=O.\mathrm{out}.
$$

The type interpretation uses KS data. The algebraic statement works for any flags and dual norms satisfying the equivariance and negation conditions in `RestrictedRoots`.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.3 p. 16 (1.3.10) and §4.3 pp. 35–37, Lemma 4.3.A and formulas (4.3.2)–(4.3.4).
- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §§2.2, 2.5 and Lemma 3.3.C for the corresponding argument with opposite orbits.
