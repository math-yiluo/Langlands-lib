# The change of the second factor as a torus pairing

`NormMultiplierStatement` states that the ratio of the second factors for two χ-data is the value of the quotient of the two scaled cocycle products at a rational torus point realizing the norm values. It gives choices for every selection of signed Galois orbits. These choices work simultaneously for all pairs of χ-data in field and Weil form and all such points.

Assume the [torus correspondence](../TransferFactor/ToralRelativeStatements.md) with its orbit evaluations. Let $D$ be a [valid regular family of root values](RootFamily.md) with a-data $A$ on the full set. Assume the Weil action reaches every Galois conjugate on the indivisible set $R$. On a torus $U$, suppose given characters $N(x)$ with the three signed index conditions of [NormComparison](NormComparison.md). The statement includes existence of a selection of one Galois orbit in each pair of opposite orbits. For each selection it supplies Langlands–Shelstad choices $C$ with exactly its [selected representatives](SignedChoices.md).

For $d\in U(F)$ satisfying $N(x)(d)=D.z(x)$ for $x\in R$, `RootValues.PairedChange` has the following content. For each pair $a,b$ of `ChiForms`, let $g$ and $h$ be the cochain products of the Weil quotient $b/a$ with choices transported from $C$, on the images scaled by `gScale` and `hScale` respectively. Both $g/h$ and $h/g$ are dual cocycles. There exist unique [root products](RootFamily.md) for $A$ and the field characters of $a$ and $b$. For any products satisfying these specifications the pairings at the abelianization of $d$ are
$$
 \langle g/h,d\rangle=\frac{\Delta_{II}(b)}{\Delta_{II}(a)},\qquad
 \langle h/g,d\rangle=\frac{\Delta_{II}(a)}{\Delta_{II}(b)}.
$$
Here $\Delta_{II}$ is the product over all Galois orbits on the indivisible roots, including both members of an asymmetric pair. The calculation uses the signed orbit variation of [RestrictedRoots](RestrictedRoots.md) to identify the product of the orbit evaluations. The torus, characters and point remain inputs to this comparison.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.3 pp. 35–37 for the second factor and §4.6 pp. 48–49 for change (4.6.3).
- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §§2.5–2.6 for the orbit cochains and §3.5, proof of Lemma 3.5.A for their evaluation.
