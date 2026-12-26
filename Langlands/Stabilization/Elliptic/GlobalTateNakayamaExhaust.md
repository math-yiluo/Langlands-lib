# Every class of the adelic quotient comes from a splitting level

The module `GlobalTateNakayamaExhaust` assembles the level-wise Tate–Nakayama maps of
`GlobalTateNakayamaClass` into one isomorphism, for a torus $T$ over a number field $F$:

$$
\big(X_*(T_{\bar F})_{\mathrm{Gal}(\bar F/F)}\big)_{\mathrm{tors}}\ \simeq\
H^1\big(F,\,T(\bar F\otimes_F\mathbb A_F)/T(\bar F)\big),
$$

characterized by the values of fixed characters computed at finite Galois splitting fields
in the sense of `HasAdelicTorusValue` (`exists_geometric_duality`). This is the
group-theoretic content of Kottwitz, *Stable trace formula: elliptic singular terms*
(1986), §2, (2.1.1), pp. 373–374, with the arithmetic normalization of the statement
`GlobalTorusTateNakayamaStatement`.

`Level F` denotes the finite Galois subextensions of $\bar F/F$
(`AdelicLocalization.Level`); the local instances `level_numberField` and `levelFintype`
make such an extension a number field with a finite Galois group.

## Exhaustion

`exists_level_levelClass`: for every class $y$ and every $D\in$ `Level F` there are
$E\in$ `Level F` with $D\le E$, a proof that $T$ splits over $E$, and a one-cocycle $z$ of
$\mathrm{Gal}(E/F)$ in $C_E\otimes X_*(T_E)$ with `levelClass` $z=y$.

Proof. A locally constant cocycle $u$ representing $y$ is right invariant under the fixing
group of some $D'\in$ `Level F` (`GaloisCohomology.Local.exists_finiteGalois_rightInvariant`).
`split_larger` gives a splitting field $E\in$ `Level F` containing $D\sqcup D'$. Then
$u(\sigma)$ depends only on $\sigma|_E$, $u(1)=1$, and the cocycle identity shows that each
value $u(\sigma)$ is fixed by $\mathrm{Gal}(\bar F/E)$. By `exists_evalTensor_eq` each value
is $\mathrm{evalTensor}(t(\sigma|_E))$; injectivity and equivariance of `evalTensor` make
$t$ a cocycle of $\mathrm{Gal}(E/F)$, whose evaluated cocycle is $u$.

## Witnesses for the values

- `evalTensor_normZeroCochain`: for a relative idele cocycle $a$ with idele lifts $b$, the
  evaluation of the norm-zero tensor cochain of $x$ (built from $a$) is the cochain
  `adelicTateCochain F T E x b` of the statement.
- `levelDuality_witness`: if $a$ represents `arithmeticClasses F E` and $x$ represents
  $\xi\in$ `levelTorsion F T E`, then $x$ has norm zero, and there is a locally constant
  cocycle $z$ of $\mathrm{Gal}(\bar F/F)$ with class $\mathrm{levelDuality}_E(\xi)$ and
  $z(\sigma)=$ `adelicTateCochain F T E x b` $(\sigma|_E)$. This combines
  `levelClassMap_spec` (the class is represented by the norm-zero tensor cocycle) with the
  previous lemma.
- `mk_mem_torsion`: a cocharacter of norm zero has torsion image in the coinvariants
  (it is killed by $|\mathrm{Gal}(E/F)|$).

## The geometric map

`geometricDuality F T E hs` is $\mathrm{levelDuality}_E\circ\mathrm{levelTransport}_E^{-1}$,
defined on the torsion of the coinvariants of `geometricAction F T`.

- `geometricDuality_add`, `geometricDuality_levelTransport`;
- `geometricDuality_injective`: from `levelOfH1_injective` and the bijectivity of
  `levelClassMap` and `levelTransport`;
- `geometricDuality_change`: for $E\subseteq L$ it is unchanged, by
  `levelTransport_change` and `levelDuality_change`;
- `geometricDuality_eq_level`: any finite Galois splitting field $E$ with an embedding in
  $\bar F$ and any $E_0\in$ `Level F` splitting $T$ give the same map; the proof passes to
  the compositum of the image of $E$ and $E_0$ in `Level F` and applies
  `geometricDuality_change` twice.

## The isomorphism

`exists_geometric_duality` fixes one splitting field $E_0\in$ `Level F` and takes
$d=\mathrm{geometricDuality}_{E_0}$.

- $d$ is injective by `geometricDuality_injective`.
- $d$ is surjective: given $y$, `exists_level_levelClass` gives $L\supseteq E_0$ and a cocycle
  $z$ at level $L$ with class $y$; the torsion class
  $\mathrm{levelTransport}_L(\mathrm{levelClassMap}_L^{-1}[z])$ is sent to $y$ by
  $\mathrm{geometricDuality}_L$, which equals $d$ by `geometricDuality_change`.
- $d$ is a homomorphism, so it gives a multiplicative isomorphism $D$.
- Values. If `HasAdelicTorusValue F T y κ v` holds with data at a splitting field $E$ and a
  norm-zero cocharacter $x$, then by `levelDuality_witness` the given cocycle is the
  witness cocycle for $\xi=[x]$, so $y=\mathrm{levelDuality}_E(\xi)$. By
  `geometricDuality_eq_level` and injectivity of $d$, $D^{-1}(y)=\mathrm{levelTransport}_E(\xi)$,
  whose value under the fixed character $\kappa$ is $\kappa(x_{\bar F})=v$
  (`torsionRestriction_apply_mk`, `levelTransport_val`). Conversely, given $D^{-1}(y)$ and
  $\kappa$ with value $v$, choose a representative $x$ at level $E_0$ and a lifted
  arithmetic cocycle; `levelDuality_witness` supplies the data required by
  `HasAdelicTorusValue`.
