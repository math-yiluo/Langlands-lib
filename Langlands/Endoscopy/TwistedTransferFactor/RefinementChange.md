# Variation of the refined splitting class

`RefinementChangeStatement` describes the change of the refined splitting class in the fixed torus under a change of twisted $a$-data. The multiplier in cohomology is the inversion cocycle class of the ratios of restricted values evaluated on coroot norms. The two splitting frames can be chosen independently for a common twisted pinning and torus embedding.

## Statement

Work over a separable closure $K/F$ with Galois equivariance of the pinned section and a model of the fixed torus given by the kernel $S$ of $\theta-1$. Use the first frame $X$ for the [gauge](RestrictedGauge.md) $g$ and for restriction of roots. Assume the Galois action on characters of $S$ has open kernel. Let $A,A'$ pull back on the roots indexed by $X$ to the two sets of absolute data $a,a'$. Take an `ADataChange.Family` on the restricted set with cocharacters the [coroot norms](CorootFibre.md) $y(\beta)$ and scalar function agreeing with $A'/A$ there. Such a family requires odd equivariant cocharacters and even equivariant scalars.

If $c,c'$ are the [refined splitting classes](RefinedSplitting.md) for these frames, then $c'=c[z]$, with

$$
z(\sigma)=\prod_{\substack{\beta>0\\ \sigma^{-1}\beta<0}} y(\beta)(A'(\beta)/A(\beta)).
$$

The signs refer to $g$. This is a cohomological step in the change calculation of Kottwitz–Shelstad, Lemma 3.4.1, obtained by comparing the [restricted products](RestrictedPart.md) before applying local duality.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §2.2 pp. 4–5 and §3.4 pp. 7–8, twisted splitting invariant and Lemma 3.4.1.
