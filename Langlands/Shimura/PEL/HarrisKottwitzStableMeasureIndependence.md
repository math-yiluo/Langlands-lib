# Independence of the stable orbital formula from the centralizer data

Two enumerations of the ordinary real classes in one stable class
have a unique matching of their indices by real conjugacy.
Exhaustiveness gives the matching in both directions, and pairwise
distinctness makes the two matchings inverse. At equal trace-density
scale, the corresponding quotient measures and ordinary orbital
integrals are identified by conjugation. The real centralizer
signs agree as well. Reindexing the sum proves equality of the
stable orbital integrals and carries the integrability conditions
across the matching.

The compact centralizer volume is independent of the normalized
definite model. These two facts propagate the stable formula from
one unit-density package for each semisimple point to every
unit-density package. Reciprocal rescaling of the compatible
quotient measures then gives the formula at every positive scale.
The comparison uses the normalizations of R. Kottwitz, *On the
λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), Lemma 3.1, printed p. 659.
[Original article](https://doi.org/10.1007/BF02100620)

`harrisKottwitzOnePackageReduction` proves
`HarrisKottwitzOnePackageReductionStatement`: for every ambient Haar measure
and function, if each semisimple point has one stable-class measure package at
density scale one satisfying the integrability, vanishing and elliptic value
conditions, then `HasStableOrbitalValues` holds for all packages. The
ordinary orbital comparison under real conjugacy is in
`HarrisKottwitzOrbitalConjugacy`, the volume comparison in
`HarrisKottwitzCompactVolumeIndependence`, and the sign comparison in
`HarrisKottwitzCentralizerSign`.
