# Regularity for interval exchanges in the suffix induction

`IntervalExchangeOrder` requires the right interval to be decreasing in real
part and every entry of the left band to have real part at least as large as
every entry of the right interval. The reversal on the right, the exchange
before or after that reversal, and the reversal at the new position then have
nonnegative real differences at their inversions.

`DiscreteSeriesOrderedAdjacentSegmentExchangeStatement` applies these bounds
when the band consists of one entry. All fine inducing blocks over ℝ or ℂ
are assumed to be irreducible admissible discrete series, including those
outside the active interval. The composite that reverses the segment and
exchanges it with its left neighbor has the range of the reversal after the
exchange, provided the local range condition holds. The condition asks that
the inner exchange be surjective or that the inner comparison reversal range
have an injective irreducible induced realization.

The proof uses the formulas for reversal and exchange of intervals to compute
the inversion bounds in the successive orders. The refinement labels preserve
order within each block and identify its permuted parameters with the labelled
fine parameters. Thus the discrete-series inversion holomorphy theorem supplies
the additional regular values on the fine space and in each grouped block.
The adjacent segment exchange criterion then gives the range equality.

This is the regularity step for the last exchange of the suffix insertion in
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Annales scientifiques
de l'École Normale Supérieure 22 (1989), Lemma I.8(ii), printed pp. 637–638.
