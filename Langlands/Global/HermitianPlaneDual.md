# Fourier transforms in polar dual coordinates

Let the rational algebra be finite dimensional and simple. Fix an
involution, a diagonal block with symmetric unit coefficients and a
rational basis $e$ for its orthogonal sum with a hyperbolic plane.
`planeDualBasis` pulls the dual basis back along `planePolarEquiv`.
Thus the polar trace form pairs $e_i$ with the new basis vector of index
$j$ by $\delta_{ij}$. Expanding a vector in $e$ and applying
`planePolar_coordinates` in the dual basis gives the dot product formula
after scalar extension to any commutative rational algebra.

`adelicPlanePairing_dual` joins the real and finite dot products using
multiplicativity of `joinAdele`. This handles all adelic frequencies.
Changing variables by `planeRow e` in the Fourier integral proves
`planeRowTest_dual_fourier`. In particular `fourierTransform_properties`
gives continuity and row domination of the transform of a row
Schwartz–Bruhat function in the dual coordinates.

`integrable_of_continuous_rowDominated` proves integrability for any
continuous dominated rational adelic row test. The norm, viewed as complex
valued, still satisfies the domination bound. Its periodization is
continuous on the compact row quotient. Absolute summability identifies
the norm of this periodization with the nonnegative sum of the norms.
Unfolding by `lintegral_eq_lintegral_periodization` therefore bounds the
integral on the row space.

Applying this result in the dual basis proves `planeFourier_isPlaneRowTest`.
Proportionality of additive Haar measures transfers integrability to the
original measure. Row domination gives absolute summability on each
lattice translate. These two conclusions in `planeFourier_properties`
supply the hypotheses of `planeFourier_inversion`, giving pointwise
inversion for every row Schwartz–Bruhat test.
