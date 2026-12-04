# The strong socle of a uniform cuspidal induction has no transposition word

Let `σ` be a central cover of `GL_{md}(F)` by `μ_n(F)` over a nonarchimedean
local field with `n` nonzero in `F` and an open local splitting. Let `A` be an
irreducible cuspidal representation of the uniform covered Levi `M̃_I` with `m`
blocks of size `d`, and let `P` be its normalized induction to the whole cover.

`kpUniformInduction_hasFiniteLength` states that `P` has finite length. The
self-Jacquet filtration `kpUniformSelfJacquetFullFiltration` has irreducible
grades, so the Jacquet module of `P` along `M̃_I` has finite length. By
`kpUniformJacquet_repLength_le`, applied to `P` through the identity Jacquet
module `kpLeviJacquet_identityIso`, this bounds the length of `P`.
`kpAdjacentInduction_jacquet_repLength` states that the Jacquet module along
`M̃_I` of the relative induction of an irreducible cuspidal representation to
the adjacent merge `M̃_J` has length two.

`kpUniformSocle_not_occurs_adjacentSwap` uses the same separating data
`z, f, y, gk` as `kpUniformWord_occurs_of_adjacent_descent`. It assumes that the
relative induction `Π` of `A` from `M̃_I` to `M̃_J` is reducible, and that `Z` is
the strong socle of `P` (`IsIrreducibleSocle`). Then the word of the
transposition `s_k` does not embed in the Jacquet module of `Z` along `M̃_I`.

The proof chooses a proper nonzero subrepresentation `S₀` of `Π`. Its relative
Jacquet module is equivalent to `A`
(`kpAdjacentRelativeJacquet_of_proper_subrepresentation`). Induction in stages
and exactness of induction embed the induction of `S₀` from `M̃_J` in `P`. This
induction is nonzero and of finite length, so it contains `Z`
(`IsIrreducibleSocle.finiteLengthSubobjectEmbedding`). On the Jacquet module of
`P` along `M̃_J`, the first-adjunction counit onto `Π` is surjective, and its
restriction to the `gk 1`-eigenspace of `y` is injective
(`equivOfSurjectiveCompEigenSubrepInclusion`). That eigenspace is the grade of
the identity word in `kpUniformAdjacentMergeFiltration`, of the same finite
length as `Π`. By naturality of the counit, the `gk 1`-eigenspace of the
Jacquet module of `Z` along `M̃_J` maps injectively into `S₀`. Its Jacquet
module along `M̃_I` therefore embeds in `A`. If the transposition word embedded
in the Jacquet module of `Z`, it would lie in this eigenspace because
`gk s_k = gk 1`. It would then embed in `A`, but `z` acts by `f s_k ≠ f 1`.
