# Moving regular interval planes

This is a pole-free contour shift for any unit direction of the Euclidean centre space. One application is moving the real base of a joined interval integral, as in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, III.6, p. 662. The analytic hypotheses are explicit and the result applies also when there are no singleton intervals.

`IsRegularIntervalStrip` requires joint measurability, holomorphy on the closed strip on almost every transverse line, and `HasIntervalCentreStripDecay`. The inverse power of one plus the full imaginary norm has exponent larger than the real dimension. It bounds the endpoint integrals absolutely by `integrable_one_add_norm`. The absolute height along a unit direction is at most the norm, so the two horizontal integrals tend to zero on each line.

`integral_eq` uses the measure-preserving unit line coordinates and Fubini to reduce to `verticalLineIntegral_sub_eq_residues` with empty pole set. It gives equality of the two wall integrals. `HeightIntervalChart.wallEntry_eq_of_regular` inserts the Weyl height test, which is entire along the line and bounded on the strip for each fixed pair of translations. Conjugating the two equal integrals gives the claimed equality of pairings.
