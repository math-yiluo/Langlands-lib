# Meromorphy of the global normalized block-swap value

In §III.1 of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
p. 650, the global intertwining operator is factored as `M = r N`. Here `r` is the global
normalizing scalar and `N` is the normalized operator. On sections unramified outside a finite
set `S` of places, `N` is the product of the local normalized operators at the places of `S`.
Each local normalized operator is a rational (finite places) or meromorphic (infinite places)
function of the parameter (§I.1, p. 607). For the interchange of the two blocks of
`GL_{r+1} × GL_{t+1}`, the Library module `GeneralLinearResidualBlockSwapGlobalNormalization`
defines the normalized value `blockSwapGlobalNormalizedValue` as an explicit quotient. This
module proves that this value is a meromorphic function of `s`. It is holomorphic at every
point where all the local normalized presentations are regular.

The setting and notation are those of `GeneralLinearResidualBlockSwapGlobalNormalization`: a
number field `F` with compact adele quotient, spectral presentations `D`, `Dd` of the two
cuspidal realizations, a finite set `S` of finite places, and the two-block archimedean
representations `π i` at the infinite places `i`.

## Entire factors

- `differentiable_determinantTwist v y`: for a finite place `v` and a fixed `y`, the determinant
  character `s ↦ determinantTwist v s y`, that is `|det y|_v` raised to the power
  `determinantExponent r t s`, is entire. Its base is a nonzero real number and the exponent is
  affine in `s`.
- `differentiable_heightPower x`: the height power `s ↦ heightPower F r t s x` at a fixed point
  is entire.
- `differentiable_balancedTwoBlockParameter`: the balanced two-block parameter
  `s ↦ ![s / 2, -(s / 2)]` is differentiable. It is the restriction of the continuous linear
  map `balancedTwoBlockParameterCLM` to the line.

## The normalizing denominator

`blockSwapGlobalNormalizingDenominator D Dd S Q P s` is the product of two terms:

- the denominators `(Q v).denAt` of the finite normalized presentations `Q v`, `v ∈ S`, at the
  balanced parameter of `s`;
- the denominators `(P i).den` of the archimedean normalized presentations `P i` at
  `placeParameter r t s`.

`blockSwapGlobalNormalizedValue` is a numerator divided by exactly this product.

- `differentiable_blockSwapGlobalNormalizingDenominator`: the denominator is entire. Each
  `(Q v).denAt` evaluates a regular function on the unramified characters at the parameter
  (`regularEval`). It is analytic in the parameter by `analyticOnNhd_regularEval`, and here it
  is composed with the balanced parameter. Each `(P i).den` is entire
  by the field `den_differentiable` of a meromorphic family, composed with the differentiable
  `placeParameter r t`.
- `blockSwapGlobalNormalizingDenominator_ne_zero hQz hPz`: the denominator does not vanish at
  `z` when every `Q v` is regular at the balanced parameter of `z` and every `P i` is regular
  at `placeParameter r t z`. Regularity of a presentation means that its denominator is nonzero
  there.

## Meromorphy

`meromorphic_blockSwapGlobalNormalizedValue S hI₀ hA₀ hI₁ hA₁ ψv ν L ε Q₀ Q hQ P hadm μS μ cf κ
g Λ f_fin f_inf` has the hypotheses of the Library theorem
`differentiable_blockSwapFlatNormalizedSum`:

- the local components of `D` and `Dd` at the places of `S` are irreducible and admissible;
- `Q` is a finite normalized presentation of the block swap for the additive characters `ψv`,
  the self-dual Haar measures `ν`, and the local factors `L` and `ε`
  (`IsFiniteBlockSwapNormalizedPresentation`, with unnormalized presentations `Q₀`);
- the permuted blocks at the infinite places are admissible `(𝔤, K)`-modules.

The local Haar measures `μS v`, `μ i`, the constants `cf v`, `κ i`, the point `g` and the flat
data `(Λ, f_fin, f_inf)` are arbitrary. Under these hypotheses the theorem states two things
about `s ↦ blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ s g Λ f_fin f_inf`:

1. it is `Meromorphic` on `ℂ`;
2. it is analytic at every `z` at which all `Q v` are regular at the balanced parameter of `z`
   and all `P i` are regular at `placeParameter r t z`.

### Proof

The numerator is the product of the following factors:

- the constant `jointCellFactor`;
- the product over `v ∈ S` of the determinant characters at `padicBlockSwapPoint v 0 g`, times
  the constant measure ratios;
- the height power at `blockSwapFiniteBase r t S g`;
- the constants `∏ cf v · ∏ κ i ^ #inv`;
- the flat normalized sum.

The sum is entire by `differentiable_blockSwapFlatNormalizedSum`, and the other factors are
entire by the lemmas above, so the numerator is entire. The denominator is entire by
`differentiable_blockSwapGlobalNormalizingDenominator`. A quotient of two analytic functions is
meromorphic at every point. It is analytic wherever the denominator does not vanish, and by
`blockSwapGlobalNormalizingDenominator_ne_zero` it does not vanish at the regular points
described above.
