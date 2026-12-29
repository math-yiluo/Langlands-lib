# Paired squares of leading centralizers in maximal split apartments

This module builds the data `Inherited.PairedSquares o o'` from two leading inputs `o` and `o'` whose orbit charts realize a common transport $r$. Paired squares are the geometric data that `leadingCentralizer_of_squares` needs. The construction is `Inherited.pairedSquares_of_pieces`. Its hypotheses are Library statements, the pairing of the two orbit conjugators, a common realized transport and invariance of the transport.

## Changes of torus

- `Chart.rechart_rechart`: changing the torus of a chart by $a$ and then by $b$ gives the change by $ba$. The conjugators multiply, and the adjoint action is multiplicative.
- `Chart.rechart_inv_expand`: changing by $a$ and then by $a^{-1}$ restores the expansion.
- `Chart.Restricts.rechart_rechart`: a restriction from a chart changed twice is a restriction from the chart changed once by the product. The proof goes field by field (`Chart.rechart_point`, multiplicativity of the adjoint action). An equation between charts cannot be used for rewriting here, because the restriction morphism has the group of the chart in its type.
- `Chart.Restricts.congr_point`: the same, for two equal changing points.
- `Inherited.OrbitCharts.left`: let `Q : OrbitCharts o` be the centralizer charts in the orbit apartment, and let $g$ be a geometric point of the Levi centralizer. The ambient chart changed by $(g\,j_L)\cdot o.g$ restricts along `Q.H.j` to the ambient centralizer chart changed by $g\,i$. This combines `Chart.Restricts.rechart` with the commuting square `Q.square`.

## The assembly

`pairedSquares_of_pieces` assumes the following.

- `LeadingSubsystemStatement`, `SubsystemChartStatement` and `SubsystemTransportStatement` for both fields.
- `FacetRechartStatement`, `FacetMaxTorusStatement`, `FacetSpecialStatement`.
- `PairedTransportersMulStatement`, `PairedTransportersRestrictStatement`, and `MaxApartmentLeviStatement` for both fields.
- The prime and rank bound `WaldspurgerGood N (ringChar k)` and `finrank ℤ D.X ≤ N`.
- Pairing of the two orbit conjugators `o.g` and `o'.g` in the Levi charts. A common transport `r` realized by both orbit charts.
- `SpecialCoveringStatement` for both fields, and invariance `t.Invariant e` of the common transport for the metric `e` (with `V` finite dimensional).

The facts on the centralizer charts come from the Library modules imported here: `Inherited.OrbitCharts.levi` (the Levi centralizer chart restricts from the ambient centralizer chart along `Q.i`), `Inherited.OrbitCharts.rationalLevi` (`Q.i` is a rational Levi subgroup of a parabolic subgroup), `Chart.Restricts.localParabolics` and `Chart.Restricts.bijective_eval`.

The proof runs in this order.

1. `Inherited.LeadingInput.orbitCharts` gives centralizer charts `Q` and `Q'` in the two orbit apartments.
2. Restricting $r$ to the Levi charts and then to the Levi centralizer charts (`SubsystemTransportStatement`, with uniqueness of restricted transports) gives one transport $u_2$ realized by both Levi centralizer charts. Normalization by the common words passes to all restricted charts.
3. `FacetMaxTorusStatement` applied to the two Levi centralizer charts gives paired transporters $g_M, g_M'$ to tori containing maximal split tori, with paired inverses.
4. `PairedTransportersRestrictStatement` carries the pairing of $g_M, g_M'$ to the Levi charts changed by `o.g` and `o'.g`. `PairedTransportersMulStatement` composes it with the pairing of `o.g`, `o'.g`. The result is the pairing of $(g_M j_L)\cdot o.g$ and $(g_M' j_L')\cdot o'.g$ in the original Levi charts.
5. `FacetRechartStatement` gives a common transport $s$ of the ambient charts changed by these products, with the Weyl condition. `OrbitCharts.left` and `SubsystemTransportStatement` restrict $s$ to one transport $u$ of the changed ambient centralizer charts.
6. `MaxApartmentLeviStatement` moves the maximal split tori from the changed Levi centralizer charts to the changed ambient centralizer charts. `FacetSpecialStatement` then gives an admissible common point $w_0$ and bases $G_0, G_0'$.
7. The inherited models $D_0, D_0'$ of the centralizers have the changed ambient centralizer charts and the changed Levi centralizer charts. Their coordinates come from `coordinatesStatement`. Their local parabolics come from `Chart.Restricts.localParabolics` with `SpecialCoveringStatement`. Height bijectivity comes from `Chart.Restricts.bijective_eval`, using invariance of $u$, which follows from that of $t$ by `Transport.Invariant.twist` (Weyl condition) and `Transport.Restricts.invariant`. The leading squares use `Q.H.j`, `Q.L.j`, `Q.square` and the representations in `Q`, with $h := g_M^{-1}$ (torus condition by `Chart.rechart_inv_expand`). The paired squares have $g := (g_M j_L)\cdot o.g$, and the inverse pairing from step 3 is the pairing of the $h$.

## Compatible leading centralizers

`leadingCentralizer_of_pieces` derives `LeadingCentralizerStatement` from the following statements: `FacetRechartStatement`, `FacetMaxTorusStatement`, `FacetSpecialStatement`, `PairedTransportersMulStatement` and `PairedTransportersRestrictStatement` for the pair of fields, and `LeadingSubsystemStatement`, `LeadingDiscriminantStatement`, `SubsystemChartStatement`, `SubsystemTransportStatement`, `MaxApartmentLeviStatement` and `SpecialCoveringStatement` for each of the two fields. It applies `leadingCentralizer_of_squares`, whose geometric hypothesis is supplied by `Inherited.pairedSquares_of_pieces`.

This module does not prove the hypotheses it assumes.
