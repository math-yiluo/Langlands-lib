# The prime factor on a common torus

This is the descent in Kaletha, *Covers of reductive groups and functoriality*,
arXiv:2209.14357v2, (4.3.1)–(4.3.4) and Proposition 4.5.1 with Remark 4.5.2.
Work on one common torus of related elements, written as an abstract group
$S$. Write $R$ for the root cover and $X$ for an extension over $S$.
The two components in a fibre product occur in the order of the extensions.

Let $p$ denote the pairing in (4.3.2), with value zero allowed for unrelated
points. Let $I$ be a character on $R\times_S X$ transforming by the sign on
$R$ and by the inverse prescribed character on $X$. The definition
`primeOnTorus` takes any lift $e$ in $R$ over $y\in X$ and sets
$$\Delta(y)=\epsilon\,p(e)^{-1} I(e,y).$$
The inverse of zero in $\mathbb C$ is taken to be zero. The scalar $\epsilon$
is one for the pinned factor and can be the root number of (4.3.4) for the
Whittaker normalization. `IsPrimeOnTorus` says that this formula holds for
every lift, that the function is anti-genuine, and that it vanishes precisely
when the scalar vanishes or the pairing vanishes on the whole fibre. If a
second pairing equals $c p$ on that fibre, its value with scalar $\epsilon'$
is $\epsilon' c^{-1}$ times the first pinned value.

`RootFactorStatement` derives this law from `DescentStatement` for a genuine
$p$. For a cover $C$ of the endoscopic torus and an auxiliary extension $P$,
suppose the comparing character $\mu$ on $C\times_S P$ has the prescribed
restrictions and that for all compatible lifts
$$\chi(e)\delta(y)=I(e,x)\mu(x,y).$$
Here $\chi$ plays the role of the genuine χ-data character and $\delta$ that
of the ordinary third-factor character. The conclusion `IsToralComparison`
applies the law both to $I$ and to `auxiliaryProduct` $\chi\delta$. It gives
$\Delta_P(y)=\Delta_C(x)\mu(x,y)$ and the inverse central action on $P$.
Thus one character identity suffices for all pinning pairings and both
normalizations. This statement concerns the descent step and assumes the
character identity. It does not construct geometric pairings or identify
the classical factors for a specific endoscopic datum.
