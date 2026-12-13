# Detecting Jacquet classes on free orbits

`FourierImage.free_test` is the regular-parameter step in the reduction of the fixed-vector Fourier image (motivated by Silberger, *Introduction to Harmonic Analysis on Reductive p-adic Groups*, 1979, §5.5.3, pp. 348–349). It uses the elementary linear independence of distinct characters.

Evaluation at the identity is invariant under the unipotent radical by the covariance of normalized induction. For each Weyl element $w$, evaluation after the given intertwiner therefore descends to a linear functional on the unipotent coinvariants. Assume that there is a vector $f$ for which those evaluations are all one, as happens for the standard spherical vector under the spherical normalization.

Evaluate the functionals on the classes of the torus translates of $f$. Covariance gives the functions $t\mapsto\delta^{1/2}(t)(w\chi)(t)$. These are distinct monoid homomorphisms when the Weyl orbit is free. Dedekind independence (`linearIndependent_monoidHom`) thus gives linear independence of the functionals. With the assumed Jacquet dimension bound, they span the whole dual, so their common kernel in the quotient is zero.
