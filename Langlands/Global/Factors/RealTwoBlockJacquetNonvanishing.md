# A compact-finite vector with nonzero continued Jacquet value at the identity

Module `Langlands.Global.Factors.RealTwoBlockJacquetNonvanishing`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement.

## Identity values of exact coefficient maps

`exists_apply_one_ne_zero`: let `B` be a nonzero exact Whittaker coefficient map
(`IsRealWhittakerIntertwiner`) on the compact-finite vectors of a rank-matched real standard module.
Then some compact-finite vector `f` has `B f 1 ≠ 0`. The proof uses
`RealExactBlockStandardEvaluation.realExactBlockStandardEvaluation`. Let `π` be the compact Banach
representation `RealStandardCompactBanach.representation ds` of the standard module. The result gives
a continuous linear functional `L` on the genuine derivative-smooth vectors
`DerivativeSmoothVectors (matrixModel ℝ (n + 1)) π`, with the Fréchet topology of these vectors. It
satisfies `B f g = L(π(g) f̃)`, where `f̃ = compactFiniteEquiv ds f` is the compact-finite smooth
vector of `f`. If `B f 1 = L(f̃)` vanished for all compact-finite `f`, then `L` would vanish on the
compact-finite smooth vectors. These are dense for the derivative topology
(`RealStandardCompactBanach.denseRange_compactFiniteEquiv`), so `L = 0`, and so `B = 0`.

## The twisted concatenation

For a twist `s`, put `shift₁ r t s = s (t+1)/N` and `shift₂ r t s = s (r+1)/N`.

- `twistedExponents z₁ z₂ s = blockCat (z₁ + shift₁) (z₂ - shift₂)`.
- `twistedList r t d₁ d₂ s = twistC shift₁ d₁ ++ twistC (-shift₂) d₂`.

Here `twistedList r t d₁ d₂ s` is the block data of the twisted standard module of `GL_N(ℝ)`
obtained from the standard modules of `d₁` and `d₂` and the twist `δ_P^(s/N)`. The parities
`blockCat p₁ p₂` and the exponents `twistedExponents z₁ z₂ s` are the character data of its ambient
principal series, obtained by expansion (`expand_twistedList` below). Note that `δ_P^(s/N)` is
`|det m₁|^(shift₁) |det m₂|^(-shift₂)`.

- `realRank_twistedList`, `expand_twistedList`: rank `r + t + 2` and expansion
  `characterList (blockCat p₁ p₂) (twistedExponents z₁ z₂ s)`.
- `realInducedBlockAt_twistedList`: the induction blocks of the twisted list have the weights of the
  induction blocks of `d₁ ++ d₂`.

## The nonvanishing profile

`exists_profile_jacquet_ne_zero`: for every `s₀` there is a compact profile `φ` of parity
`blockCat p₁ p₂` with two properties. Its standard section at `twistedExponents z₁ z₂ s₀` lies in
`realStandardModule (r + t + 2) (twistedList r t d₁ d₂ s₀)`. And
`canonicalJacquetFamily (-a) hφ (twistedExponents z₁ z₂ s₀) 1 ≠ 0`. The proof uses two spaces of
`O(N)`-finite vectors. Write `D = twistedList r t d₁ d₂ s₀` and `Z = twistedExponents z₁ z₂ s₀`.
The first space is the standard module `realStandardKFinite N D`. The second is its ambient principal
series `realStandardKFinite N (characterList (blockCat p₁ p₂) Z)`, which is the module of the
expansion of `D`, and the first lies in the second (`realStandardKFinite_le_expand`).

- The canonical map `B = canonicalJacquetMap (-a) (blockCat p₁ p₂) Z` is an exact Whittaker
  coefficient map on the ambient principal series, for the Whittaker character
  `realWhittakerCharacter a` (the map is built with the parameter `-a`), and it is nonzero (`realGodementCanonicalModel`, `canonicalJacquetMap_ne_zero`).
- Its restriction to the standard module of `D` is exact and nonzero
  (`isRealWhittakerIntertwiner_restrict`, `RealPrincipalSeries.restrict_expand_ne_zero`).
- `D` is rank-matched, so `exists_apply_one_ne_zero` for `D` gives a vector `F` of the standard module
  of `D` with nonzero coefficient at `1`.
- The profile is the restriction of `F` to `O(N)` (`compactRestriction`). Its standard section at `Z`
  is `F` again (`standardSection_compactRestriction`), which lies in the standard module of `D`. The
  continued functional at `Z` on this section is `B F` (`canonicalJacquetMap_standardSection`), so it
  is nonzero at `1`.

The existence of a local vector whose Whittaker function is nonzero at the identity is the
archimedean step in Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), proof of
Theorem 5.1, p. 352 (PDF p. 57). The proof here is internal.
