# The relative-series basis in the constant term of an Eisenstein series

Delorme's relative series (4.1) has a defining sum over
`Q_s(F) \ Q(F)` in the chamber of absolute convergence. The constant-term formula
(4.2) sums the resulting pieces over the rational parabolic double cosets. The
indices with full source intersection `P_s = P` give the series in (4.3),
using the transported parameter `sλ`. These are the indices removed in
Delorme's description of the exponents of the remainder (4.4).

`AdelicGroupPoints.relativeEisensteinTerm` uses the twist
`ψ(γ g) m_{Q_s}(γ g)^μ` for the Iwasawa height of `Q_s`. The argument `γ` runs over
`RelativeRationalCosets F (eQ ≫ q) q`. `relativeEisensteinSeries` is the
unconditional sum of these terms. The inputs may be arbitrary functions on
`G(𝔸)`. The construction uses Lean's chosen representatives and totalized sum.

`relativeEisensteinSeries_eq_sum_finBasis` applies `Basis.sum_equivFun` and
evaluates the resulting expansion at each `γ g`. Distributivity through the
height factor gives a finite sum of twisted basis vectors. The proof
interchanges the finite sum with the coset sum by `Summable.tsum_finsetSum`.
It takes summability of each twisted basis series separately and uses
`tsum_mul_left` to extract the coordinate.

`relativeEisensteinSeries_add_parameterRestrict` shifts the parameter by the
restriction of a complex character parameter of `Q`. The height restriction
formula identifies the additional factor with the height power for `Q` at
`γ g`. Each representative `γ` lies in the rational image of `Q`, so this
factor equals the height power at `g`. The factor comes out of the coset sum
by `tsum_mul_left`.

`relativeEisensteinSeriesContinuation_add_parameterRestrict` carries this
transformation law to a meromorphic continuation `H`. For a fixed evaluation
point, the translated continuation and the original continuation multiplied by
the height power are meromorphic. They agree on the portion of the open
agreement region in their common holomorphy domain. The open region is
assumed nonempty and preserved by the given shift. The scalar identity
theorem applies in the supplied linear chart and gives the shift identity
where both parameters are in the holomorphy domain of `H`.

`exists_relativeEisensteinSeries_imaginaryShift` assumes that real
character restriction from `Q` to `Q_s` is injective. It takes the shift
subspace to be the range of this restriction in the real coordinates for
`Q_s`. The inverse of the linear equivalence onto the range gives the
surjective map \(L\) to the real parameter space of `Q`. Imaginary
parameters commute with restriction, so translation by \(v\) in the range
changes the complex parameter by the restriction of \(i L(v)\). The
continued shift identity applies because both imaginary parameters lie in
the holomorphy domain. The theorem also uses
`contDiff_comp_imaginaryParameter` to obtain continuity in the real
coordinates for each adelic evaluation point.

`StandardBruhatConstantTermData.eisensteinConstantTerm_sub_sum_relativeEisensteinBasis`
uses `standardBruhatConstantTerm`, the constant-term formula for the actual
standard intersection parabolics and the chosen minimal Bruhat
representatives. `b.FullSourceIndex` consists of representatives for which
`b.sourceIndex w = I`, where \(I\) is the inducing index. Thus the source
intersection parabolic is the whole inducing parabolic.

In `normalizedIntertwiningValue`, the Weyl parameter is
`b.transportedParameter w lam`. It restricts the source parameter to the
source intersection and transports it using the Levi conjugation
`(b.piece w).conjugation` and the target intersection's Levi retraction
`b.targetLeviRetraction w`. The field `weylLevi` of the same Bruhat piece
identifies the conjugation with the representative `b.lift w` in the cell
integral. Multiplying `b.intertwiningValue` by the inverse of the target
height power at that parameter is the normalization of the integral in
(4.2). Here `b.intertwiningValue` retains the constant term of the inducing
function along the source radical. For a full-source cell this is the
original radical, and left invariance and the total mass one of the
quotient measure identify its constant term with the inducing function.

The supplied submodule of each full-source cell contains the normalized
intertwining values in the regular chamber. Twisting them by the same
Weyl parameter cancels the inverse height factor.
`relativeBasisTerm` and `relativeBasisSeries` use that parameter in the
relative terms of the fixed basis. The basis lemma then expands the actual
cell sum. The dependent finite index pairs each full-source cell with its
basis indices. Subtraction of their sum from the constant term leaves the
proper-source cells. The maximum of the thresholds for the constant-term
formula and the supplied data for the basis series and `E` gives the common
regular region.

`eisensteinConstantTerm_sub_sum_eqOn_continuedRemainder` propagates the
decomposition from the regular chamber to a common holomorphy domain.
For each adelic argument, it multiplies the coefficient and relative-series
continuations in a linear chart and adds the finitely many products to the
continuation of the complementary sum. The sum agrees with the actual constant
term on the part of the regular chamber in this domain. The regular chamber
is open and nonempty in the chart, so the scalar meromorphic identity theorem
gives the equality throughout the domain.

This continuation argument takes pointwise meromorphy on the common domain
as an input for the actual constant term, each coefficient and relative-series
continuation, and the aggregate complementary sum. Agreement with their regular
formulas is also an input. Identifying the full-source sum with the weak constant
term on the imaginary axis uses (4.3) for the same `E`.

## Sources

- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
  109107, §4.1, (4.1)–(4.4), pp. 16–17.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein
  series*, J. Amer. Math. Soc. 37 (2024), 187–234, Lemma 6.10, (6.17),
  pp. 208–209.
