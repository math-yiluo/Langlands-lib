# Zariski density for a real hull centralizer

`Langlands.RealReductive.hullTorusCentralizer` proves
`HullTorusCentralizerStatement`. For a commuting set of `†`-fixed elements of
`R.lieAlgebra`, it shows that a polynomial vanishing on the ordinary identity
component of the centralizer in `R.hull` vanishes on the whole centralizer.
The proof uses the polynomial-density clause of `R.IsConnectedRealPoints`.

## One Lie element

The argument works in a closed subgroup `H` of the units of the ambient real
algebra. Fix a symmetric Lie element `X`. Its commutator operator has real
weights on the ambient algebra and on the Lie algebra of `H`, by the positive
trace form. Write `P` for the projection onto the negative weights along the
nonnegative weights, and `Q` for the projection onto weight zero. The same sign
splitting of the Lie algebra gives local exponential coordinates
`x = exp a · exp b` for `x` near the identity in `H`, with `a` of negative weight
and `b` of nonnegative weight. This uses `IsExpLieAlgebra.exists_exp_mul_exp`.
See [TorusCentralizerWeights](TorusCentralizerWeights.md).

For such an `x`, set `y = exp(-a) - 1`. It has negative weight and satisfies
`(1 + y)x = exp b`. Since `exp b` has nonnegative weights, this gives the linear
elimination equation `P(yx) = -P(x)`. Projecting `exp b` to weight zero gives
`exp(Q b)`. The weight decomposition of the Lie algebra makes `Q b` a Lie
element as well. The path `t ↦ exp(t · Q b)` lies entirely in the centralizer of
`X` in `H`, so `exp(Q b)` belongs to its identity component.

Suppose `p` vanishes on that centralizer component. The polynomial elimination
and substitution construct a polynomial `q` whose value on these local products
is `d(x)^n p(exp(Q b))`. Thus `q` vanishes near the identity in `H`, and analytic
continuation gives vanishing on the identity component of `H`. The assumed
polynomial density then gives `q = 0` on `H`. For a centralizing unit `g`, the
elimination equation has the solution `y = 0`, and `Q(g) = g`. Its linear part
is right multiplication by `g` on the negative weights with inverse right
multiplication by `g⁻¹`. Consequently `d(g) ≠ 0` and `q(g) = d(g)^n p(g)`, which
implies `p(g) = 0`. See [TorusCentralizerPolynomial](TorusCentralizerPolynomial.md).

## A commuting set

Finite dimensionality gives a finite subset of the specified set with the
same linear span and hence the same centralizer. Centralizing its elements one
at a time preserves closedness. Each next element still lies in the Lie
algebra of the intermediate subgroup because its real one-parameter subgroup
commutes with the elements already centralized. Induction now gives the
polynomial-density property for the whole centralizer. The initial subgroup
is the closed hull, and `RealReductiveGroup.mem_lieAlgebra` supplies the required
one-parameter subgroups there.

## Sources

- Borel, *Linear Algebraic Groups*, second enlarged edition, Corollary 11.12,
  printed p. 152, proves connectedness for algebraic centralizers of tori.
  The Lean proof obtains the real identity-component density conclusion
  directly via local factors and polynomial continuation.
  `borel-1991-linear-algebraic-groups-second`, SHA-256
  `7c62e6b8fdb26c0490a3cce4afbd8c9d0c02fb90a1f03e21699bd21ecdfca16e`.
- Clozel–Delorme, *Le théorème de Paley–Wiener invariant pour les groupes de
  Lie réductifs. II*, §0, printed p. 193, uses the group of real points of a
  connected reductive group.
  `clozel-delorme-1990-invariant-paley-wiener-II`, SHA-256
  `dd70f4069fdeec6fc31e44557f239080f5c169743dc8aa2de5b69659da594432`.
- Wallach, *Real Reductive Groups I*, §2.1.1, printed p. 42, gives the
  symmetric linear realization and its Lie algebra convention.
  `wallach-1988-real-reductive-groups-i`, SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
