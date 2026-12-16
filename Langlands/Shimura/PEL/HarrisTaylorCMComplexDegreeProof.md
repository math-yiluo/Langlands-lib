# Compatibility of the integral period pairing with CM averaging

`InitialPolarization.complexDegree` proves `ComplexDegreeStatement`.
The integral representative $g$ of the positive multiple of the average
is a polarization by `polarization_of_average`. Apply the same
`complexPolarizationRiemann` equivalence, with the same sign of the
complex exponential generator, to the initial polarization and to $g$.
Call their Riemann forms $\Omega$ and $\Omega'$.

For the first form the regular unit frame with both multipliers equal to
one supplies the away frame by splitting the full adelic comparison. For
the second, the finite Weil identities give the absolute determinant in
any integral basis by `complexWeilFormDegree`. The constant degree
hypothesis identifies it with $N$ at any point of the dual.

To relate the two normalized forms, take the finite-adelic period image
$v(x)$ of $1\otimes f(x)$, with $f$ the given frame. Naturality gives
$\rho(a)v(x)=v(ax)$. For either polarization, evaluating the full rational
Weil pairing on $v(x),v(y)$ gives the image of its normalized form under
one injective linear map from the rationals into the rational Tate twist.
This map is the negative of the rational inclusion in the exponential
basis, accounting for the normalization of the period form. The evaluation
identity follows from `adelicWeil_adelicRationalPeriodEquiv` on pure tensors.

Evaluation on these vectors is linear in the rational homomorphism to the
dual. Expand the representative of the average and apply
`rationalWeilAlongHom0BilinearMap_pullback` to each summand. Both arguments
are multiplied by the same trace basis element. Injectivity now gives the
claimed equality over the rationals, including the multiplier $q$.
