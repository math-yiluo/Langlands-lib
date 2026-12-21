# Passing arithmetic weight bounds to ordinary truncations

`ordinaryMixed` proves [OrdinaryMixedStatement](OrdinaryMixed.md).
Fix a separated scheme $X$ of finite type over a finite field $k$, a
prime $\ell$ invertible in $k$ and a complex embedding $\iota$ of the
coefficient field. Let $K,L$ be bounded constructible complexes on $X$.
Suppose the Weil realization $R K$ has weights at most $w$. In degree $i$
the bound on the Weil sheaf $H^i(R K)$ is $w+i$.

## Transferring the sheaf maps

Write $F$ for inclusion of constructible Weil sheaves followed by the
equivalence with the condensed model, and $G$ for geometric fibre pullback
with Frobenius descent. The comparison `realizationOrdinaryIso` is
$$
 F(H^i(R K)) \simeq G(H^i K).
$$
Apply cohomology to `finiteBaseNativeDescentComparison` and use the
isomorphisms commuting the two exact functors with cohomology.

Suppose there is a monomorphism $H^i L\to H^i K$ or an epimorphism
$H^i K\to H^i L$. The functor $G$ preserves each of these properties.
The lemma `transferSubOrQuot` conjugates the resulting map by the
comparison isomorphisms for $K$ and $L$, then lifts it through $F$ by
fullness. Faithfulness reflects the monomorphism or epimorphism.
The Weil sheaf lemmas `IsMixedOfWeightsAtMost.of_mono` and
`IsMixedOfWeightsAtMost.of_epi` therefore give the same bound $w+i$ on
$H^i(R L)$. Applying this argument independently in every degree proves
`arithmeticWeightLE_of_ordinary`. No compatibility between the maps in
different degrees is needed.

## The truncation maps

By [ordinary_truncations](OrdinaryBoundsProof.md) both ordinary
truncations are bounded constructible. For $i\le n$, the cohomology of
$\tau_{>n}K$ vanishes in degrees $i-1$ and $i$, so the truncation
triangle gives an isomorphism $H^i(\tau_{\le n}K)\to H^i K$. Use it as
a monomorphism. For $i\ge n$, the cohomology of $\tau_{<n}K$ vanishes in
degrees $i$ and $i+1$, so $H^i K\to H^i(\tau_{\ge n}K)$ is an
isomorphism. Use it as an epimorphism. In each discarded degree the
truncated cohomology is zero and hence a subobject of $H^i K$. The
degreewise result gives the original upper bound $w$ for both truncations.
