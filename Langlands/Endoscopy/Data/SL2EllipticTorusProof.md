# Ellipticity and outer automorphisms of the norm-one-torus datum of $\mathrm{SL}_2$

`Langlands.Endoscopy.Data.SL2EllipticTorus.ellipticCardOut` proves
[`EllipticCardOutStatement`](SL2EllipticTorus.md). For every topological group
$W$ and open subgroup $W_E$ of index two, the datum $D$ constructed in
`SL2EllipticTorus` is elliptic and $|\mathrm{Out}(D)|=2$. The same involution
$s$ controls both parts of the proof.

Write $T(t)=\mathrm{diag}(t,1,t^{-1})$ for `torus t`, $\widehat T$ for its image,
$n$ for `weyl` and $s=T(-1)$ for `sElt`. The group $\mathcal G'$ of $D$ consists
of the pairs $(g,w)$ with $g c(w)^{-1}\in\widehat T$, where $c(w)$ is $1$ on
$W_E$ and $n$ elsewhere. Taking $w=1$ gives `mem_datum_dual`, identifying
`D.dual` with $\widehat T$. The upper left entry recovers $t$, so $T$ is
injective. Consequently $s\ne 1$ and $T(t)^2=1$ forces $t=\pm1$
(`sElt_ne_one`, `eq_one_or_sElt`).

## Ellipticity

In [`EndoscopicDatum.IsElliptic`](Basic.md) the fixed center consists of
$g\in\widehat T$ such that $(g,1)$ commutes with $\mathcal G'$. The index
assumption supplies $w\notin W_E$, so $(n,w)\in\mathcal G'$. Commuting with
this pair gives $gn=ng$. Since $ngn^{-1}=g^{-1}$ by `weyl_conj_torus`,
we get $g^2=1$. Conversely, both $1$ and $s$ satisfy the commutation condition,
the latter by `sElt_conj`. Thus `fixedCenter_eq` identifies this set with
$\{1,s\}$. Its identity component is a finite subset of $\mathrm{GL}_3(\mathbb C)$,
hence discrete. A preconnected discrete set containing $1$ equals $\{1\}$,
which lies in the ambient center. This proves `datum_isElliptic`.

## The two outer classes

For $g\in\mathrm{Aut}(D)$, `EndoscopicDatum.conj_mem_dual` puts $gsg^{-1}$
in $\widehat T$. Conjugation preserves the order of $s$, so the uniqueness
of the nonidentity involution forces $gsg^{-1}=s$. The matrix calculation
`centralizer_sElt` now applies directly. It gives $g=T(t)$ or $g=T(t)n$
(`aut_cases`).

The Weyl element itself belongs to $\mathrm{Aut}(D)$ (`weyl_mem_aut`). It lies
in the ambient dual group and commutes with $s$. To see that $(n,1)$
normalizes $\mathcal G'$, note that $n$ normalizes $\widehat T$ by inversion and
commutes with every $c(w)$. Hence for $y=g c(w)^{-1}$ the condition
$yn\in\widehat T$ is equivalent to $ny\in\widehat T$. These are exactly the
membership conditions for $(g,w)(n,1)$ and $(n,1)(g,w)$ in $\mathcal G'$
(`weyl_normalizes_endoscopicGroup`).

Every element of $\widehat T$ belongs to the kernel $K$ of the map to
$\mathrm{Out}(D)$ by [`EndoscopicDatum.dual_le_outKernel`](Out.md).
But $n\notin K$. An inner action on the abelian group $\widehat T$ fixes
$T(2)$, while $n$ sends it to $T(2^{-1})$. Equality would imply $2^2=1$
in $\mathbb C$ (`weyl_notMem_outKernel`). Finally `datum_card_out` uses the
relative index criterion `Subgroup.relIndex_eq_two_iff_exists_notMem_and`.
Every $g\in\mathrm{Aut}(D)$ satisfies $g\in K$ or $gn\in K$ by `aut_cases`
and $n^2=1$. Thus $1$ and $n$ represent the two classes in the quotient,
whose `Nat.card` is the relative index by definition.
