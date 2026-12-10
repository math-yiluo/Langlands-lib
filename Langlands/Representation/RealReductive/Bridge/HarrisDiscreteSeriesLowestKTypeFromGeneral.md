# The lowest compact type of a Harris summand from the general discrete-series statements

Module `Langlands.Representation.RealReductive.Bridge.HarrisDiscreteSeriesLowestKTypeFromGeneral`,
namespace `Langlands.RealReductive.Bridge`.

The setting is that of `HarrisDiscreteSeriesLowestKTypeStatement D C coeff` (module
`…Bridge.HarrisDiscreteSeriesLowestKTypeStatement`). `D` is central simple unitary data of rank `n`
over a CM extension `F / E`, `C` is a choice of Harris signature charts with distinguished place
`C.distinguished`, and `coeff` is an algebraic coefficient representation on a finite-dimensional
`L`-vector space `W`. The places `E →+* ℝ` carry the instance `Fintype.ofFinite`, as in
`…Bridge.HarrisPacketLowestKTypeMatrixReduction`, and decidable equality is classical.

## The statement

`HarrisDiscreteSeriesLowestKTypeFromGeneralStatement D C coeff` states that two general
statements, both for `U(n - 1, 1)` presented as `clozelNoncompactUnitary n`, imply
`HarrisDiscreteSeriesLowestKTypeStatement D C coeff`:

- the lowest `K`-type statement `DiscreteSeriesLowestKTypeStatement (clozelNoncompactUnitary n)`
  (Borel–Wallach II.5.2), and
- Harish-Chandra's parametrization statement
  `DiscreteSeriesParametrizationStatement (clozelNoncompactUnitary n)`.

Lean: an implication between three `Prop`s. The two general statements are taken at universes
`0, 0, h`: the algebra and the group of `clozelNoncompactUnitary n` lie in `Type`, and the Hilbert
spaces lie in `Type h`. The Harris statement is taken at universes `u, v, w, a, h`, with the same
`h`.

## The proof

`harrisDiscreteSeriesLowestKType_of_general` composes three implications already in the Library:

1. `harrisDistinguishedDiscreteSeriesLowestKType_of_general` (module
   `…Bridge.HarrisMatrixUnitaryLowestKType`): the two general statements imply
   `HarrisDistinguishedDiscreteSeriesLowestKTypeStatement n`, the statement for one place.
2. `harrisMatrixDiscreteSeriesLowestKType_of_distinguished C.distinguished` (module
   `…Bridge.HarrisMatrixLowestKTypeFromDistinguished`): the statement for one place implies the
   matrix statement `HarrisMatrixDiscreteSeriesLowestKTypeStatement n C.distinguished`. That is the
   statement for the matrix group indexed by all the real places `E →+* ℝ`, whose factors away
   from `C.distinguished` are compact.
3. `harrisDiscreteSeriesLowestKType_of_matrix D C coeff` (module
   `…Bridge.HarrisPacketLowestKTypeMatrixReduction`): the matrix statement implies the statement
   for a Harris packet summand.

## Provenance

The statement is derived. It records the reduction of the lowest compact type of a Harris packet
summand to two general theorems on discrete series:

- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, second edition, AMS, 2000, II.5.1–5.3, printed pp. 40–41.
- Harish-Chandra, *Discrete Series for Semisimple Lie Groups II. Explicit Determination of the
  Characters*, Acta Math. 116 (1966), Theorem 16, printed p. 96.

The general theorems are applied to `U(n - 1, 1)`, the group at the distinguished place.
