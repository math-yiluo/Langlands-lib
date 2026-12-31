# Regular and singular terms with lifts at real and finite places

Work with the products, test sums and presentations of `MixedProductComparison`.
`Mixed.Lifts` specifies two kinds of choices.

* On regular global rows in `W`, choose the finite sheets `σ` and a real
  lift `τ` projecting to the real sample.
* For each index `k` above `π k` and **each** finite local tuple `w` in
  the window, choose a real lift `κ k w` of `z (π k)` and finite sheets
  `η k w` over the components of `w`. These points may be singular and
  need not be sampled by a global row. Each finite sheet includes the
  projection and character conditions of `FinitePlaceOrbits`.

`targetExpansion` sums regular lifted rows against `b` and adds the sum
of the lifted readings at `(k,w)` against finitely supported masses `c k`.
The latter use ordinary, genuine or auxiliary target tests even when the
finite component is singular. `centralRead_eq` and `targetRow_eq` apply
`Sheet.read_eq` and `read_transport` to identify both readings with
ordinary evaluation after `down` times the product of the local weights.
Consequently `targetExpansion_eq` replaces `b` by `scaleRegularMass` with
`regularWeight`, and `c` by `centralMass` with `centralWeight`. The latter
uses `twistMass` pointwise before grouping any equal projections. The units
preserve supports and admit reciprocal weights, so `centralMass` is onto.

For the source, take compatible finite orbit quotients for `N` and real
orbital rows `R` satisfying `RealFormula`, the equality to the ordinary
regular transfer times the real lift weight. For instance `root_eq` gives
this for root sums with projecting lifts, non-norms and compatible real
orbit measures. Assume `z` has zero imaginary coordinates and use the
signed orbital measures `A` at these central points. `sourceExpansion`
uses the lifted orbital products on regular rows. Its remaining terms
use the signed real orbits with coefficients `p` integrated against the
ordinary finite transfer, which is defined also at singular finite points.
`sourceExpansion_eq` descends the regular terms by `finiteOrbital_eq` and
`RealFormula`. The singular source terms keep their given coefficients.

`agreement_iff_expansions` assumes a nonempty finite family of distinct real
places, a globally nonsquare radicand remaining nonsquare at all selected
places, an open window, real Borel Haar group measures and
`CalibratedOrbits` for `p` against **the weighted** `centralMass c`.
It identifies lifted regular agreement with equality of the two expansion
sums for every regular mass `b` at these fixed singular coefficients.
The proof descends both sides, applies `Mixed.regularAgreement_iff_expansions`
and uses the inverse weight on `b` to recover every ordinary regular mass.
