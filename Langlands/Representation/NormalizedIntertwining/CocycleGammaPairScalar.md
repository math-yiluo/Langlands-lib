# The gamma composition of a block pair on a dense open set

The proposition `GammaCompositionFor F ψ ν π i j` (`CocycleGammaComposition`)
gives the composite of the two opposite self-dual unnormalized intertwiners
for the exchange of blocks `i` and `j` only on some nonempty open set of
parameters. This module continues the relation to a dense open set, in the
form `InverseScalarOn` used by the telescoping lemmas of
`CocycleGammaTelescope`.

## Nonvanishing of gamma factors

`isBlockPairGammaFactor_ne_zero` shows that a rational function `G` with
`IsBlockPairGammaFactor F ψ ν A D G` is nonzero. If either block size is zero
the predicate is `False`. Otherwise it is a Langlands pair gamma factor, and
`IsLanglandsPairGammaFactor.ne_zero` applies.

`isOpen_dense_eval_pair_ne_zero` shows that for a nonzero polynomial `P` and
distinct indices `i ≠ j`, the set of parameters `s` with
`P(q^{-(s_i - s_j)}) ≠ 0` is open and dense, where `q` is the residue
cardinality. The function `s ↦ P(q^{-(s_i - s_j)})` is the evaluation of the
regular function `aeval (pairRegular T i j 1) P`, which is entire. It is not
identically zero: `exists_eval_spectralPoint_ne_zero` gives a real `x` with
`P(q^{-x}) ≠ 0`, and the parameter `Pi.single i x` attains this value. The
zero set of a nonzero entire function has dense open complement.

## Two scalar identities

`intertwining_eq_div_smul_of_smul_eq` and
`intertwining_smul_eq_of_eq_div_smul` convert between the two forms of a
scalar relation between intertwining maps. If `c a = b` with `b ≠ 0`, then
`c · X = ι` is equivalent to `X = (a / b) · ι`. The first lemma proves the
forward direction and the second the reverse.

## Continuation

`inverseScalarOn_of_gammaComposition` assumes `UnnormalizedPresentationExistence`,
irreducible admissible blocks `π`, distinct indices `i ≠ j`,
`GammaCompositionFor F ψ ν π i j`, and rational functions `G₁` and `G₂` that
are block-pair gamma factors of `(π_i, π̃_j)` and `(π_j, π̃_i)`. It concludes

`InverseScalarOn (swap i j) (swap i j) (swap_mul_self i j) π c`,

with `c(s) = G₂(q^{-(s_j - s_i)}) · G₁(q^{-(s_i - s_j)})`. So for any
self-dual presentations `M₁` of `M(swap i j, π, ·)` and `M₂` of
`M(swap i j, (swap i j)π, ·)`, there is a dense open set of parameters `s`
where `M₁` is regular at `s`, `M₂` is regular at the permuted parameter, and
`c(s) · M₂.value((swap i j)s) ∘ M₁.value(s) = inducedIdentity`.

The proof clears denominators and continues the identity analytically.

1. Write `a(s)` for the product of the denominators of `G₂` and `G₁` evaluated
   at `q^{-(s_j - s_i)}` and `q^{-(s_i - s_j)}`, and `b(s)` for the product of
   the numerators. Both are evaluations of regular functions. Where
   `a(s) ≠ 0`, the gamma scalar satisfies `c(s) a(s) = b(s)`.
2. `UnnormalizedPresentationExistence` gives a self-dual presentation `E` of
   `M(swap i j · swap i j, π, ·)`. Since this permutation is `1`,
   `unnormalized_value_of_eq_one` shows that `E` is regular everywhere with
   value `inducedIdentity`. Its rescaling `R = E.rescale b a` has denominator
   `b · E.den` and numerator `a · E.num`, so `R.value(s) = (a(s)/b(s)) ·
   inducedIdentity` wherever `b(s) ≠ 0`.
3. Let `D` be the intersection of the regular sets of `M₁` and `M₂` (open and
   dense by `isOpen_dense_regular`) with the sets where all four numerator and
   denominator values are nonzero (open and dense by
   `isOpen_dense_eval_pair_ne_zero` and the nonvanishing of the gamma
   factors). On `D ∩ U`, which is nonempty because `D` is dense and `U` is a
   nonempty open set, the hypothesis gives `c · M₂.value ∘ M₁.value =
   inducedIdentity`. So `M₂.value ∘ M₁.value = R.value` there, and
   `cleared_of_value_comp` gives the cleared identity
   `R.den · M₂.num ∘ M₁.num = M₁.den · M₂.den · R.num`.
4. `comp_eq_of_eqOn_open` extends the cleared identity from the nonempty open
   set `D ∩ U` to all parameters.
5. On `D`, `value_comp_of_cleared` recovers `M₂.value ∘ M₁.value = R.value =
   (a/b) · inducedIdentity`, and the second scalar identity gives
   `c · M₂.value ∘ M₁.value = inducedIdentity`.

## The relation at every regular parameter

`InverseScalarOn` only gives some dense open set of parameters. A dense open set
can miss a lower-dimensional family of parameters, such as the refined
parameters of a coarse family. `smul_comp_eq_of_inverseScalarOn` therefore
states the relation in cleared form at every regular parameter.

Let `ρσ = 1` and let `a`, `b` be regular functions, neither identically zero,
with `c(s) a(s) = b(s)` wherever `a(s) ≠ 0`. If `InverseScalarOn σ ρ π c` holds,
then for self-dual presentations `P` of `M(σ, π, ·)` and `Q` of
`M(ρ, σπ, ·)`, at every `s` where `P` is regular at `s` and `Q` at `σs`,

`b(s) · Q.value(σs) ∘ P.value(s) = a(s) · inducedIdentity`.

The proof repeats steps 2–4 above. The identity presentation `E` of `ρσ = 1`
is rescaled to `R = (a/b) · E`. On the dense open set where `InverseScalarOn`
holds and `a` and `b` do not vanish (open and dense by
`IsEntire.isOpen_ne_zero` and `IsEntire.dense_ne_zero`), the relation gives
`Q.value ∘ P.value = R.value`. `comp_eq_of_eqOn_open` then extends the cleared
identity `b E.den · Q.num ∘ P.num = P.den Q.den · a · E.num` to every
parameter. At a regular `s`, `E.num(s) = E.den(s) · inducedIdentity` and the
three denominators are nonzero. Dividing by them gives the stated relation.
It holds even where `b(s) = 0`, at points where `R` itself is not regular.
