# Character values at regular semisimple points of `det⁻¹(N)`

The module `Langlands.BaseChange.SubgroupCharacter.DeterminantPreimageRegularValues` proves
that, for a nonarchimedean local field `F` of characteristic zero, an open subgroup `N` of `Fˣ`
and `n : ℕ`, the character of an irreducible admissible representation of the open subgroup
`det⁻¹(N)` of `GL_n(F)` has a local value at every element regular semisimple in `GL_n(F)`:
near such an element the character distribution is a constant multiple of Haar measure. The
proof is the Library's compact averaging argument (module
`Langlands.BaseChange.TwistedCharacter.OperatorLocalConstancy`, with the identity automorphism),
applied to the group `det⁻¹(N)`. Its geometric inputs are proved here for `det⁻¹(N)`.

## Pushforwards on `GL_n(E)`

`locallyConstantTwistedPushforward_of_compactSubmersion F E σ l n hSub K δ hσ hδ` is a public copy
of a private lemma of the module `Langlands.BaseChange.TwistedCharacterRegularValuesGeometry`. Let
`F` be a nonarchimedean local field of characteristic zero, `E` a finite reduced `F`-algebra with
its module topology, `σ` an `F`-algebra automorphism of `E` with `σ ^ l = 1` (`hσ`), and `hSub`
the Library's `CompactSubmersionPushforwardStatement`. Then for every compact open subgroup `K`
of `GL_n(E)` and every σ-regular `δ` (`hδ : IsSigmaRegular σ l δ`), the Library's
`HasLocallyConstantTwistedConjugationPushforward (entrywiseAut σ n) K P δ` holds, with `P` the
upper triangular subgroup: for every compact open subgroup `L` of `P`, the image of the product of
the Haar probability measures of `K` and `L` under `(k, p) ↦ k y σ(k)⁻¹ σ(p)` does not change
for `y` near `δ`.

## Passing to an open subgroup

- `map_normalizedHaar_of_surjective f hf hs`: the image of the Haar probability measure of a
  compact group under a continuous surjective homomorphism onto a compact group is the Haar
  probability measure.
- `subgroupComapInclusion H P`: for subgroups `H, P` of a group `G`, the homomorphism from
  `P ∩ H`, as the subgroup `P.comap H.subtype` of `H`, to `P`. It is continuous
  (`continuous_subgroupComapInclusion`) and, when `H` is open, an open map
  (`isOpenMap_subgroupComapInclusion`).
- `compactOpenSubgroupToAmbient H hH P L`: for `H` open (`hH`), the image in `P` of a compact
  open subgroup `L` of `P ∩ H`, a compact open subgroup of `P`.
- `hasLocallyConstantPushforward_subgroupComap H hH K hKH P δ hG`: let `G` be a second-countable
  topological group, `H` an open subgroup, `K` a compact open subgroup of `G` contained in `H`
  (`hKH`), `P` a subgroup of `G` and `δ ∈ H`. If the compact conjugation pushforwards of `G` for
  the identity automorphism, `K` and `P` are locally constant at `δ` (`hG`), then so are those of
  `H` for `K` and `P ∩ H` (as subgroups of `H`). The proof identifies the image in `G` of the
  pushforward on `H` for a compact open subgroup `L` of `P ∩ H` with the pushforward on `G` for
  `compactOpenSubgroupToAmbient H hH P L`, by `map_normalizedHaar_of_surjective`.

## Cartan geometry of `det⁻¹(N)`

Let `v` be the valuation of `F`, `O` its ring of integers and `integralRange v n` the image of
`GL_n(O)` in `GL_n(F)`; `rankPrincipalLevel F n a` is the principal congruence subgroup of level
`a`; `diagonalUnits u` is the diagonal matrix with diagonal `u`; and `torus ϖ lam` is the diagonal
matrix `diag(ϖ ^ lam i)`. These are from the Library.

- `integralRange_eq_rankPrincipalLevel_zero' F n`: `integralRange v n = rankPrincipalLevel F n 0`
  (a public copy of a private lemma of the module `Langlands.Group.GL.UpperTriangularCartan`).
- `valuation_det_le_one_of_mem_integralRange hx`: the determinant of `x ∈ integralRange v n` has
  valuation at most `1`.
- `diagonalUnits_mem_integralRange u hu`: if every `u i` and its inverse have valuation at most
  `1`, then `diagonalUnits u ∈ integralRange v n`.
- `exists_diagonalUnits_det_eq hx`: for `x ∈ integralRange v n` there is `u` with
  `diagonalUnits u ∈ integralRange v n` and the same determinant as `x` (for `n ≥ 1`, the
  diagonal `(det x, 1, …, 1)`).
- `conj_mem_rankPrincipalLevel hd hx`: for `d ∈ integralRange v n` and `x` in
  `rankPrincipalLevel F n a`, also `d⁻¹ x d ∈ rankPrincipalLevel F n a`.
- `determinantPreimageIntegral n N hN`: for `N` open (`hN`), the compact open subgroup
  `integralRange v n ∩ det⁻¹(N)` of `GL_n(F)`.
- `determinantPreimageCartanSet n N ϖ`: the elements of `det⁻¹(N)` of the form `(torus ϖ lam)⁻¹ d`
  with `lam` antitone and `d ∈ integralRange v n`.
- `determinantPreimage_cartanCoverage n N hN hϖ`: for a uniformizing element `ϖ` (`hϖ`), the
  Library's `HasCartanCoverage` holds for `determinantPreimageIntegral n N hN` (as a subgroup of
  `det⁻¹(N)`) and `determinantPreimageCartanSet n N ϖ`: every `g ∈ det⁻¹(N)` is `k m j` with `k, j`
  in the first and `m` in the second. From the Library's Cartan decomposition
  `g = b⁻¹ (torus ϖ lam)⁻¹ a⁻¹` with `a, b` integral, `exists_diagonalUnits_det_eq` gives integral
  diagonal `d₁, d₂` with the determinants of `b⁻¹` and `a⁻¹`. Then `k = b⁻¹ d₁⁻¹` and
  `j = d₂⁻¹ a⁻¹` have determinant `1`, so they lie in `det⁻¹(N)`, and
  `m = d₁ (torus ϖ lam)⁻¹ d₂ = (torus ϖ lam)⁻¹ (d₁ d₂)` because diagonal matrices commute.
- `determinantPreimage_cartanContraction n N hN hϖ`: the Library's `HasUniformCartanContraction`
  holds for the upper triangular elements of `det⁻¹(N)` and `determinantPreimageCartanSet n N ϖ`:
  for every open subgroup `U` of `det⁻¹(N)` there is a compact open subgroup `L` of the upper
  triangular elements with `m⁻¹ p m ∈ U` for all representatives `m` and all `p ∈ L`. A principal
  level `rankPrincipalLevel F n a` contained in `U` exists by the Library's
  `exists_pos_rankPrincipalLevel_subset`, and `L` is its upper triangular part. For
  `m = (torus ϖ lam)⁻¹ d`, `m⁻¹ p m = d⁻¹ (t p t⁻¹) d` with `t = torus ϖ lam`. The Library's
  `torus_conj_mem_rankPrincipalLevel_of_upperTriangular` puts `t p t⁻¹` in the level and
  `conj_mem_rankPrincipalLevel` keeps it there.

## Regular values

`DeterminantPreimageRegularValuesStatement.{u', uV'}` states: for every nonarchimedean local
field `F` of characteristic zero in universe `u'`, every `n : ℕ` and every open subgroup `N` of
`Fˣ`, with `det⁻¹(N)` carrying the subspace topology of `GL_n(F)`, every irreducible admissible
complex representation `ρ` of `det⁻¹(N)` on a space in universe `uV'` and every `g ∈ det⁻¹(N)`
regular semisimple in `GL_n(F)` (the Library's `IsRegularSemisimple`: separable characteristic
polynomial), there is `c : ℂ` with `HasCharacterValue ρ hρ g c` (module
`Langlands.JacquetLanglands.LocalCharacter`): for every Haar measure `μ` on `det⁻¹(N)`, the
character distribution of `ρ` for `μ` equals `c μ` on the tests supported in some open
neighbourhood of `g`.

`determinantPreimageRegularValues` proves it. With `σ = 1` and `l = 1`, `g` is σ-regular, and
`locallyConstantTwistedPushforward_of_compactSubmersion` (with the Library's
`compactSubmersionPushforward`) gives the local constancy of the pushforwards of `GL_n(F)` for
`determinantPreimageIntegral n N hN` and the upper triangular subgroup at `g`.
`hasLocallyConstantPushforward_subgroupComap` transports it to `det⁻¹(N)`. With the Cartan
coverage and contraction above, the Library's `conjugationAverage_eventuallyEq_of_pushforward`
shows that the average over the compact subgroup of the conjugates of `ρ(y)` does not change for
`y` near `g`. The Library's `exists_hasTwistedCharacterValue_of_eventuallyEq` and
`hasTwistedCharacterValue_one_iff` then give the character value.

## Origin

This is Harish-Chandra's local constancy of characters on the regular set, by averaging over a
compact open subgroup: Harish-Chandra, *Admissible invariant distributions on reductive p-adic
groups*, with notes by S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999
(https://doi.org/10.1090/ulect/016), Theorem 16.3, printed p. 75; for non-connected reductive
groups, Clozel, *Characters of non-connected, reductive
p-adic groups*, Canad. J. Math. 39 (1987) (https://doi.org/10.4153/CJM-1987-008-3), §3.3,
Theorem 1, printed p. 153. Here the argument is applied to the open subgroup `det⁻¹(N)` of
`GL_n(F)`, and the Cartan representatives of `GL_n(F)` are adjusted by integral diagonal matrices so that the compact factors have determinant `1`.
