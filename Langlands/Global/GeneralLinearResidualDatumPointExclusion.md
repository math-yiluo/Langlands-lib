# Excluding fixed sections by a meromorphic two-block value

`HasBlockSwapPointExclusion` tests the ordinary block-swap integral for two
blocks of size $r+1$ at points of their Levi. Let $x$ be the value of the
input section at such a point and $I(s)$ the integral there on the relative
line. `ExcludesFixedValue I x` requires, when $x\ne 0$, a meromorphic
function on the plane agreeing with $I$ on some right half-plane, analytic
at zero and taking a value different from $x$ there. For example, a value
$-c x$ with $c>0$ suffices, whatever the size of $c$. The condition places
no requirements at points where $x$ vanishes.

`hasNoFixedSection_of_point_exclusion` assumes this test for sections of
`IsSection T (dualRealization T)` for each split-trivial cuspidal realization
$T$. It proves `HasNoFixedSection` for any adjacent pair in any shape,
which implies `HasOriginSign` by `HasNoFixedSection.sign`. The two-block
test remains a hypothesis.

## Comparison with the multivariable continuation

`HasSlotExpansion.value` evaluates a swap expansion at zero using any
meromorphic scalar continuation regular there and agreeing with the
operator in the indicated right half-plane. A regular chamber patch
provides agreement near a parameter $t$ where $g(t)\ne0$ for
$g(x)=x_i-x_j$. The meromorphic function $R$ of one variable has only
countably many points of nonanalyticity. Its analytic locus is therefore
path connected. The map $z\mapsto (z/g(t))t$ sends this locus into a
single component of its preimage under $g$. That component contains zero
and meets the patch even if $R$ is singular at $g(t)$ itself.

On this open component `eq_of_hasLocalDenominators` compares $R\circ g$
with the meromorphic coefficient sum evaluated at the specified adelic
point. The sum is defined at zero, so its value is $R(0)$. This argument
allows singularities away from zero without prescribing their orders.

## Reduction to the repeated realization

Equality of the two cuspidal classes gives equal ranks and, by
`cuspidalOperatorMultiplicityOne`, equal realizations. The formula
`exists_blockSwap_normalizedLevi_eq` then transfers the test to the
normalized Levi slice. `ExcludesFixedValue.transport` absorbs the inverse
half character and the exponential of the negative target height. At zero
the exponential is one, so the multiplier also transports the input value.

Suppose a section fixed by the adjacent interchange has nonzero value at
$p$. Use `exists_normalizedCompact` and separate the adjacent pair from
the other Levi blocks as in `GeneralLinearResidualDatumLeviOrigin`.
The common nonzero multiplier gives a nonzero input for the normalized
two-block test on `adjacentOuterSection`. Rescaling its continuation back
to $p$ and applying `HasSlotExpansion.value` forces equality with the input
at zero, contradicting the test.
