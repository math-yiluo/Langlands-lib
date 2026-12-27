# The second factor from two torus representatives

`RootFamilyStatement` asserts that the restricted root set and the values of the root and coroot norms attached to a splitting frame depend only on the geometric point modulo $1-\theta$ and the restriction of the dual point to the fixed subgroup's cocharacters. Galois stability of the two classes gives all the descent laws of `RootValues.Valid`. For regular values and given auxiliary data there is then a unique `RootProduct` satisfying `IsSecond`.

Let $K/F$ be a separable closure. For a [splitting frame](RestrictedGauge.md) $X$, a point $t\in T_K(K)$ and a dual point $s$, `rootValues` consists of the full restricted root set $R$ and the functions

$$
 n(x)=s\left(\sum_{\alpha_{\rm res}=x}\alpha^\vee\right),\qquad
 z(x)=\left(\sum_{\alpha_{\rm res}=x}\alpha\right)(t).
$$

Here both sums use all the absolute roots in a fibre. Thus $z$ uses the [actual character values](RootEvaluation.md) and $n$ evaluates the [coroot sums](CorootFibre.md). Equality of the two dual restrictions characterizes equality up to dual twisted conjugation by [FixedDualStatement](FixedDual.md). The stability assumptions are `RationalModuloTwist` on the geometric side and `GaloisModuloTwist` on the dual side.

`Valid` records Galois and negation stability for $R$ and its indivisible subset, invariance of the doubling flag, Galois invariance of $n$, Galois equivariance of $z$, inversion of both values under negation, and equality of both values at a root and its double when both belong to $R$. These are consequences of the two orbit sums and the [doubling identities](FoldedNorm.md).

`Regular` requires that the KS argument `SimultaneousTransfer.rootArgument` be nonzero at each indivisible root for any unit denominator. This condition is imposed separately from the two stability assumptions. The construction `roots` restricts the $a$-data from $R$ to the indivisible roots. Given $\chi$-data there, `IsSecond` specifies the particular [orbit product](RestrictedRoots.md) using the finite root fields and the flag for type R2. Uniqueness concerns this product with its specified indexing, for the given data. It does not assert independence of $\chi$-data.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.3 pp. 15–16 on root and coroot norms and §4.3 pp. 35–37, especially Lemma 4.3.A, equations (4.3.2)–(4.3.4).
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §3.4 pp. 7–8 for the coroot norm criterion in terms of the dual point.
