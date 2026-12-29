# Measured rows on a strict Jacquet coset

`LocalGroup.orderedStrict` proves [the strict coset comparison](OrderedStrict.md)
by giving a single pair of labels for all measured rows. It assumes
[`Descent.StrictOrbitStatement`](LocalPrincipalStrict.md) and applies it
with ordinary conjugation on the open subgroup $H$ and its Levi $M$.

## Identifying the tests

Fix the deep level $T$, put $K=T.K$ and $z=b^n$, and write $i$ for the
chart inclusion. By `C.inclusion`, the chart level $V=i^{-1}(K)$ is exactly
`T.preimage`, so the compactness hypothesis applies to $V$. Write $e_{J,t}$
for the mass-one test `DeepLevel.coset` on $Jt$ with the Haar measure of
its group. The Levi test and the lifted test on $H$ are
$$
  \varphi=e_{V,h},\qquad F=r(zh)^{-1}e_{K,i(zh)},
$$
where $r$ is the chart root. Indeed `C.half` identifies the character
used by `T.imageCoset` with the inverse of this root. Thus the two tests
agree with those of strict descent. The hypothesis `StrictCoset` supplies
right invariance of both Haar measures and strictness at $zh$, and $z$
is central because $b$ is central.

## Support and equality of labels

Take $v(x)=x.\mathrm{value}(F)$ and $w(y)=y.\mathrm{value}(\varphi)$,
including the discriminant multipliers in `Orbit.value`. The nonzero set
of $\varphi$ is $S=Vh$. In fact $\varphi(m)$ is the normalized indicator
of $V$ at $mh^{-1}$ times the invertible Haar scaling factor at $h$,
and the compact open subgroup $V$ has positive finite volume.

For either group an orbit missing the nonzero set has value zero.
On each quotient representative the trivial character leaves only the
test at a conjugate, so the integrand vanishes identically. This proves
the support condition for $w$. By the first clause of `StrictOrbitStatement`,
any orbit meeting $F$ contains $i(zm)$ for some $m\in S$, which proves
the support condition for $v$. If the Levi class meets $S$ and the two
orbits satisfy `Corresponds`, the second clause supplies `Transports`.
The comparison [of normalized orbital values](LocalPrincipalTransportValue.md)
then gives $v(x)=w(y)$. These are precisely the three conditions in
`Cut.CosetLabels`.

## Recovering the packet rows

[`Measured.eval_eq`](OrderedDescentProof.md) uses the measure-preserving
quotient identification of each term. In the coefficient $a_j/D_j$ the
divisor cancels the discriminant multiplier of that term’s label. For an
ambient row, the extension of $F$ by zero to the packet group restricts
to $F$ on $H$. For a Levi row the coordinate map is the identity and the
test is $\varphi$ on both sides. Applying the lemma in these two cases
recovers the two packet orbital integrals without any dependence of the
labels on the chosen presentations of the rows.
