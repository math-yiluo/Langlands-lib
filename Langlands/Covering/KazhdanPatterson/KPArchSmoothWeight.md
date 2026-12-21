# Local smoothness of the archimedean weights

`LocalSmoothWeight p w` means that at every point $e$ of the cover, the weight $w$ agrees near $e$ with $F\circ p$ for some function $F$ smooth at $p(e)$ in matrix coordinates. The two weights considered here are the transfers of the constant function one. They multiply the substituted spherical test in `KPArchMatchingTest`.

In the real quadratic cover, `realMinusSquare` is the element of the projection kernel given by the local Hilbert pairing of $-1$ with itself. The diagonal section over $-I$ has this square by `diagonalSection_neg_neg`. The kernel is central of exponent two, so `pow_eq_of_map_eq_of_central_kernel` gives the same square for every lift of $-I$. The real Hilbert symbol identifies the coefficient with the nonidentity quadratic root of unity. A faithful character takes it to a nonidentity complex square root of one, hence to $-1$, which is unchanged by inversion. `smooth_realWeight` applies `PolarSection.smooth_transfer` with this sign and the constant spherical function.

For a complex splitting, the factor in the kernel varies continuously and the finite kernel is discrete. Near each point `complexTransfer` therefore multiplies the radial weight by a fixed character value. `smooth_complexWeight` follows by composing complex scalar multiplication with `smooth_radialTransfer` over the reals.
