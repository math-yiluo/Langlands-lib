# Block scalar translation of corrected stars

`kpLeviStar_translates` constructs a central element of the covered Levi over the $n$th power of a block scalar. Its powers multiply the original block star to give the stars of the corresponding translates, whenever each block power is regular semisimple.

For one block, the scalar laws in odd and even degree, including the quadratic sign law on regular powers, identify the translated star with a product. In its first coordinate the determinant twist on the power is trivial. The block comparison with cochain one has the same simplification because the torus pairing is bilinear and the coefficients have exponent dividing $n$. Multiplying the coordinate identities therefore gives the one-step formula with the section at the embedded block scalar power. This section differs by a central kernel element from the power of a lift of the block scalar, which is central in the Levi. Regularity persists under scalar multiplication, so induction gives all translates.

`kpLeviStar_ambient` upgrades agreement of first coordinates to equality using the prescribed projections. `kpLeviStar_ratio` cancels a common central shift. It then uses that two lifts in the same fiber have first-coordinate quotient equal to the first coordinate of their group quotient. Applying this identity in each block factors the ambient ratio.
