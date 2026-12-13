# Tensor factors from Levi characters

`kpLeviTensorFromCharacters` proves `KPLeviTensorFromCharacters`. It isolates
the inference from a character identity to the vanishing criterion and
factor comparison in J. Zou, *Local metaplectic correspondence and applications*,
Remark 3.3 and Proposition 3.4 on pp. 10–11, Proposition 3.10 (2) and its proof
on pp. 13–16 (`zou-2023-local-metaplectic-correspondence`, SHA-256
`5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`).

## Inputs

Assume `KPTensorStarTraceStatement` (character proportionality for genuine
metaplectic tensors) and `KPEllipticRootGeometry` (elliptic power fibres and
density). Take a characteristic-zero nonarchimedean local field containing a
primitive `n`-th root of unity for `n > 0`. In every rank use the Steinberg
family with central kernel, coefficient maps taking defects to the inverse
of the chosen Hilbert pairing or inverse pairing `H`, initial parameter zero
and determinant twist of parameter `c`. Fix local splittings and a common
faithful coefficient character. For any nonempty block shape of rank `r`
consider a smooth linear Levi module `J` and a genuine smooth covered Levi
module `Jt`. Require the following two properties of this pair.

* If `Jt` is nonzero, its character has a nonzero value at some `kpLeviStar`
  where every block power is regular semisimple.
* At every such tuple of regular powers, the character value is zero if
  `J` is zero. Whenever `J` is equivalent to an external tensor of irreducibles
  `τ i`, the value equals the product of `kpLinearRootTrace` of those factors
  divided by `kpCharacterLiftConstant F r n c`.

Here a value always includes admissibility and the local distribution identity.
The pair need not be realized as Jacquet modules.

## Conclusions and proof

If `J` is zero, detection and uniqueness of the local value force `Jt` to be
zero. For the other conclusions take a supplied external tensor decomposition
of `J` with irreducible essentially square-integrable factors `τ i` of scalar
characters `χ i`.

If `Jt` is nonzero, the nonzero product at a detecting tuple has every factor
nonzero. `kpLinearRootTraceCancellation` shows that each `χ i` kills `μ_n(F)`.
Conversely, under this central condition `kpEllipticRootTraceSeparation`
supplies one nonzero root trace per block. The ambient constant is positive,
so the tuple gives a nonzero character value. A subsingleton representation
has zero integrated action and hence zero character. This proves the equivalence.

Finally suppose `Jt` is a genuine metaplectic tensor product with any given
ambient central character and block comparison map. Suppose its block factors
lift to essentially square-integrable linear `ρ i` with scalar characters
trivial on `μ_n(F)`. The nonzero intertwiner in the tensor predicate makes
`Jt` nonzero. `IsKPCharacterLift.blockStarValue` rewrites each block lift
using the root trace, by uniqueness of local character values and cancellation
of the nonzero Weyl factor. The tensor hypothesis and the pair identity now
give proportional products of the two families of root traces. Fix all
coordinates except one at points where the first product is nonzero.
`proportional_factor` divides by the remaining fixed factors from the first
product to compare that coordinate up to a constant. Elliptic separation
gives equivalence of `τ i` and `ρ i` for each `i`.
