# The exact partial pair order at one over totally complex fields

`Langlands.Global.cuspidalPartialPairOrderOneTC` proves
`CuspidalPartialPairOrderOneTCStatement.{u, uQ}` with both universe
parameters. Fix a totally complex number field `F` with compact
adelic quotient. Two Library theorems give the hypotheses of the
fieldwise comparison `cuspidalPartialPairOrderOneAt_of_pairPole`
at `F`:

- `cuspidalPairPoleAt_of_TC` specializes the totally complex
  completed pole theorem `CuspidalPairPoles.cuspidalPairPoleTC`,
  at the universe `u` of the field for both parameters, to
  `CuspidalPairPoleAt F`;
- `cuspidalPairBoundaryNonvanishingTC F` is boundary nonvanishing
  `CuspidalPairBoundaryNonvanishingAt F` of the supplied partial
  products at the original universes.

The fieldwise comparison, proved in the
[reduction module](CuspidalPartialPairOrderOneReduction.md), twists
both cusps by determinant norm powers so that they become trivial
on the split centre. Unitarity of the central characters makes the
two exponents `a` and `b` purely imaginary. The completed-order
comparison `CuspidalPartialPairOrderOne.completedOrder_eq` removes
the archimedean factors, taken with the actual parameters of the two
realizations (over a totally complex field only complex places
occur), and the finite factors at the omitted places. These factors
are holomorphic and nonzero on the line `Re s = 1`, so the partial
order at one equals the completed order at the shifted point
`1 + a + b`. For a contragredient pair the shift
`a + b` is zero and the completed profile gives order `-1`. For
the other pairs the completed profile bounds the order below by
zero at the shifted point, and boundary nonvanishing gives the
upper bound zero. The contragredient criterion is the one of the
statement: equal ranks, with the first realization transported
along the rank equality.

## Sources

The normalization and the completed pole profile follow Getz–Hahn,
*An Introduction to Automorphic Representations*
(`getz-hahn-2024-automorphic-representations`), Theorem 11.7.1,
printed p. 309 (PDF p. 320). The exact order at one of the partial
product is the one used in the logarithmic limit of Jacquet–Shalika,
*On Euler Products and the Classification of Automorphic Forms II*
(`jacquet-shalika-1981-euler-ii`), Theorem 4.1 and its proof,
printed pp. 805–806 (PDF pp. 30–31). The boundary nonvanishing
input is Shahidi, *On Certain L-Functions*, Theorem 5.2, printed
p. 353 (`shahidi-1981-certain-l`), proved in the Library over
totally complex fields.
