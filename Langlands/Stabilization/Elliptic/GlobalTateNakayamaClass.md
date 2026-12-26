# The arithmetic Tate–Nakayama map at a splitting level

The module `GlobalTateNakayamaClass` defines, for a torus $T$ over a number field $F$ and a
finite Galois extension $E\subseteq\bar F$ of $F$ splitting $T$, the Tate–Nakayama map

$$
\mathrm{levelDuality}_E:\ \big(X_*(T_E)_{\mathrm{Gal}(E/F)}\big)_{\mathrm{tors}}
\longrightarrow H^1\big(F,\,T(\bar F\otimes_F\mathbb A_F)/T(\bar F)\big),
$$

normalized by the arithmetic global fundamental class. It proves that this map is a
homomorphism that does not depend on $E$, that the evaluation map from
$H^1(\mathrm{Gal}(E/F),C_E\otimes X_*(T_E))$ is injective, and it identifies the torsion
coinvariants at level $E$ with those of the geometric cocharacters. This is the construction behind
Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §2, (2.1.1), pp. 373–374:
cup product with the fundamental class $u_{E/F}$ followed by evaluation of idele classes at
cocharacters.

## Tate's conditions and the class map

- `arithmetic_spec` records the defining properties of `arithmeticClasses`
  (generation, restriction, inflation and local compatibility of the arithmetic family of
  global fundamental classes).
- `arithmetic_isTateClass`: the class `arithmeticClasses F E` satisfies Tate's conditions
  (`Tate.IsTateClass`) for the idele class representation of $\mathrm{Gal}(E/F)$: for every
  subgroup $S$, $H^1(S,C_E)=0$ and the restriction of the class to $S$ generates
  $H^2(S,C_E)$ with order $|S|$. It is derived from `fundamentalClass_subgroupConditions`.
- `levelTensor_spec`: by `finiteTensor` (with `Tate.freeTensorCup` and
  `Tate.normZeroCocycle`), $H^1(\mathrm{Gal}(E/F),C_E\otimes X_*(T_E))$ is finite and there
  is a unique isomorphism from the torsion coinvariants `levelTorsion F T E` to it which is a
  tensor class map (`IsTensorClassMap`) for every two-cocycle representing the arithmetic
  class. The lattice $X_*(T_E)$ is free of finite rank because $T$ splits over $E$.
- `levelClassMap F T E hs` is that isomorphism, and `levelClassMap_spec` its defining
  property.
- `levelDuality F T E hs` is `levelClassMap` followed by `levelOfH1` (evaluation of
  $H^1(\mathrm{Gal}(E/F),C_E\otimes X_*(T_E))$ in the adelic quotient);
  `levelDuality_add` and `levelDualityHom` (with `levelDualityHom_apply`) make it a
  homomorphism.

## Independence of the splitting field

`levelDuality_change`: for $E\subseteq L$, both finite Galois splitting fields inside
$\bar F$, $\mathrm{levelDuality}_L(\mathrm{torsionInclusion}\,\xi)=\mathrm{levelDuality}_E(\xi)$.
The proof chooses relative idele cocycles representing the arithmetic classes at $E$ and
$L$, takes the cochain $b$ supplied by the inflation property in `arithmetic_spec`, and
applies `levelOfH1_change` with $m=[L:E]$; the order of the class at $L$ is
$[L:F]=|\mathrm{Gal}(L/F)|$ by the generation property, and
$[L:E]\,|\mathrm{Gal}(E/F)|=|\mathrm{Gal}(L/F)|$ by the tower law.

## Transport to geometric cocharacters

- `coinvariantsTransport` (with `coinvariantsTransport_mk`): an additive equivalence of
  lattices compatible with a surjection of acting groups induces an isomorphism of
  coinvariants; `torsion_map_coinvariantsTransport`, `torsionTransport` and
  `torsionTransport_val` restrict it to torsion.
- `levelTransport F T E hs`: extension of cocharacters from $E$ to $\bar F$
  (`cocharacterLattice.towerExtension`, bijective since $T$ splits over $E$, and compatible
  with restriction $\mathrm{Gal}(\bar F/F)\to\mathrm{Gal}(E/F)$) identifies `levelTorsion F T E`
  with the torsion of the coinvariants of `geometricAction F T`. `levelTransport_val`
  computes it on representatives, and `levelTransport_change` shows that it commutes with
  `torsionInclusion` for $E\subseteq L$.

## Injectivity

`H1π_eq_zero_of_levelClass_eq_one`: if the evaluated class of a cocycle $z$ of
$\mathrm{Gal}(E/F)$ in $C_E\otimes X_*(T_E)$ is trivial, there is $a$ in the adelic quotient
with $\mathrm{evalTensor}(z(\sigma|_E))=a\,\sigma(a)^{-1}$ for all $\sigma$. Taking
$\sigma|_E=1$ shows that $a$ is fixed by $\mathrm{Gal}(\bar F/E)$, so
$a=\mathrm{evalTensor}(t)$ by `exists_evalTensor_eq` (which uses Hilbert's Theorem 90).
Equivariance and injectivity of `evalTensor` (`evalTensor_injective`) then give
$z(g)=g(-t)-(-t)$, so $z$ is a coboundary. `levelOfH1_injective` follows, since
`levelOfH1` is a homomorphism.
