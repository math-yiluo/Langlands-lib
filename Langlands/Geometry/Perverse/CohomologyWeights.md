# Cohomological weights and separation

Let $X$ be separated of finite type over the field with $q$ elements and
let $K$ be a bounded constructible Weil complex with coefficients in
$\overline{\mathbf Q}_\ell$, for $\ell$ invertible on $X$. Use the weights
of [WeilWeights](WeilWeights.md) relative to $\iota$.
`Langlands.Geometry.Perverse.CohomologyWeightsStatement` compares the
geometric cohomology groups as Frobenius modules. It gives
$$
 H^{-i}_c(\bar X,D K)\simeq H^i(\bar X,K)^\vee
$$
for all integers $i$. If $K$ has weights at most $w$, then
$H_c^i(\bar X,K)$ has weights at most $w+i$. If $K$ has weights at least
$w$, then $H^i(\bar X,K)$ has weights at least $w+i$. The latter bound
means that every geometric Frobenius eigenvalue $\alpha$ satisfies
$|\iota(\alpha)|\ge q^{(w+i)/2}$, as in `FrobeniusWeightGE`.

In the second case the space of Frobenius invariants vanishes for
$w+i>0$. More generally a Frobenius-equivariant linear map from any
Frobenius module of weights at most $v<w+i$ to $H^i(\bar X,K)$ is zero.
If $X$ is proper and $K$ pure of weight $w$, ordinary cohomology is pure
of weight $w+i$. No diagonalizability of Frobenius is asserted.

These consequences of stability for the structure map and duality use the
weight conventions of Beilinson, Bernstein and Deligne, *Faisceaux pervers*,
Astérisque 100 (1982), §§5.1.8 and 5.1.13–14. The fixed-vector conclusion
is the numerical argument used in the proof of Proposition 5.1.15. Here it
applies to cohomology with a given lower bound. Applying it to geometric
Ext groups also requires a weight bound for the relevant internal Hom.
