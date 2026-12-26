# Valuation coordinates for ordinary orbital integrals

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3, printed
pp. 56–57, asks for rapid decay in the height variable of an exceptional
finite place. The unnumbered local expansions on these pages use the same
height variable for all characters. This construction puts the **full**
local height image of a connected reductive group into finite-dimensional
normed coordinates for use with `valuationChart`. It takes the identity
twist. The source's character and measures are retained throughout.

## Coordinates

Let $v$ be the simultaneous integer valuations of rational characters and
let $r$ be the rank of the actual image of $v$. `valuationCoordinates`
sends `rationalReductiveValuationBasis` to the standard generators of
$\mathbb Z^r\subset\mathbb R^r$. The latter subgroup is `valuationLattice`,
full by `valuationLattice_full`. `ordinaryChart` has origin zero and uses
these coordinates, with the sup norm on $\mathbb R^r$.

For the identity automorphism, every rational character is fixed. The
logarithmic value on $\chi$ is $-\log(q)\,v(g)(\chi)$ where $q$ is the
residue cardinality. In `ordinary_log_ker`, evaluation on every fixed
character and $q>1$ identify the kernel of `twistedLog` with that of the
valuation image projection, using `rationalNormLogarithm_ker` and
`rationalValuationImageProjection_ker`. `ordinaryLogEquiv` passes between
the two images through this common quotient and applies the coordinate
isomorphism. `ordinaryLogEquiv_height` checks the result pointwise.
The isomorphism reindexes heights and need not preserve a metric.

## Compact slices and orbital values

`ordinaryChart_cut` compares point indicators using injectivity of the
isomorphism. Surjectivity gives the same compact slice condition at all
heights. The common level condition on a test is unchanged, so the two
almost compact submodules coincide. `ordinaryTestEquiv` acts by the
identity on functions. `ordinaryChart_slice` proves equality of the
resulting compact tests at corresponding heights.

For `A : SourceSpace F` with `A.α` the identity, `ordinarySourceChart`
uses the regular normalized orbital integrals `A.D.normalized A.d`.
The cutoff property follows from `sourceChart` by precomposing the cutoff
with `ordinaryLogEquiv`. Its compact test system is definitionally
`A.tests` and `ordinarySourceChart_orbital` shows that the normalized
orbital values also agree on almost compact tests. No quotient by an
additional central height subgroup is taken here.
