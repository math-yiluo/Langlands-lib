# Orthogonality of cutoff coefficients of division units

`distribution_cutoff_eq_zero_of_uniformizer_eq` gives the vanishing of the
trace of a cutoff inverse coefficient on an inequivalent irreducible with
the same action of the scalar period. The coefficient integrated against
that representation gives a linear operator in the coefficient vector.
After pairing with a linear functional, the equivariance of this operator is
`PeriodicWindow.integral_window_comp_mul_left`. The matching scalar actions
make its integrand periodic, and compactness of the norm-order level sets
gives the required integrability. Schur's lemma forces the intertwiner to
vanish.

This is the cutoff version of compact Schur orthogonality used in
Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques*, 1984, Introduction §g (p. 37). The same periodic integral gives
the split coefficient intertwiner in `SupercuspidalCutoffTraces`.
