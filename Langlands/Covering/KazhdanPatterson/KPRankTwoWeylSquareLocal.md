# Square estimates for Weyl vectors on the imaginary line

`SampledTwistExpansion` records the finite coordinate description used for the Borel determinant family. For every parameter $\lambda$, the induced convolution of $\varphi_i$ by a fixed test is $\omega_i$ times a linear combination of fixed twisted inducing forms $v_r$. The coefficients $d_{ir}(\lambda)$ are holomorphic in coordinates on the whole parameter space. A single fixed matrix applied to finitely many evaluations of the untwisted convolution computes these coefficients.

`SampledTwistExpansion.weylVector_squareLocal` assumes the family of inducing forms has the ambient Haar `LocalBessel` estimate. It proves `VectorSquareLocal` for the vectors selected in the standard expansions by either fixed sign on the relative line.

The empty family is immediate. Otherwise take a Weyl representative from any one member. The common sign implies equality of the Weyl parameters by `weylParameter_eq_of_line_eq`. Thus `exists_sharedScattering` and `SharedScattering.on_imaginary` give an expansion using the same output forms and scattering coefficients for every member, with the original twists and the coordinates $d_{ir}$.

The imaginary parameter path is real linear, so its value at $t$ is $t$ times its value at one. `LocalBessel.sampledCoordinates` gives the local square estimate along this path for each $d_{ir}$, as every inverse twist has modulus one. The scattering coefficients are smooth on the path by `smoothOnLine`, since the entire imaginary locus is in their regular domains. Finally `weylVector_restriction` identifies the represented sections almost everywhere. Applying `TwistedInducedForm.bounded` and `squareLocal_of_twisted_sum` gives the result in the weighted Levi model.
