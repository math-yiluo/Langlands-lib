# Convergence chamber on the archimedean segment slice

The comparison of the normalized operators in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)* (1989), §I.10, printed p. 639, uses the fine
parameter obtained by restoring the order of the segments and reversing
the entries within each segment. At position \(a\) of segment \(i\) the
resulting parameter is \(t_i+x_i+k_i-a^{\mathrm{rev}}\), with positions
numbered from zero.

`reversedQuotientSegmentParameter_eq_refinedParameter` checks this formula at each
flattened block. A fine inversion of a permutation of whole segments lies
over an inversion of the coarse permutation. The shifts are fixed, so
`exists_refinedChamber_bound` provides a coarse threshold that makes every
fine real difference exceed the threshold of the fine presentation.
`exists_segmentQuotientConvergenceBound` applies the fine presentation
property at those parameters to obtain its regularity and its equality
with the convergent integral.
