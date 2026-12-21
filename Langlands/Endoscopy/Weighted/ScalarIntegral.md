# Integrality of an extended local Levi datum

`ScalarPinning.rootTangent` views a simple root vector for a pinning split by
$E/F$ as a tangent point of the original group with coefficients in $E$.
Consider two towers $F\subset E\subset L$ and $F\subset K\subset L$ with the
same composite and with $L/E$ algebraic. `rootTangent_extension` shows that
the corresponding vector of the transported pinning becomes the original
vector with its coefficients extended from $E$ to $L$. This follows from
`ScalarPinning.rootVector` and `ScalarPinning.kernel_extendVector`.
`rootTangent_target` gives the same comparison after applying the differential
of a group homomorphism, by naturality of both coefficient changes.

`LocalLevi.scalarExtension_integral` applies these identities when $F,K$ are
nonarchimedean local fields with separable closures $E,L$. In addition to the
hypotheses for `LocalLevi.scalarExtension`, assume that the map $E\to L$ is
surjective and preserves and reflects integrality. Then an integral local Levi
datum gives an integral extended datum.

Indeed, every simple root upstairs corresponds to one downstairs by
`ScalarPinning.simple`. The two tangent identities allow
`LocalModel.primitive_baseChange` to transfer primitivity to each ambient
vector and to the image of each Levi vector. For the torus condition,
`LocalLevi.integralLeviTorus` supplies a model of the common torus.
`IntegralLeviTorus.baseChange` extends it along the valuation ring map, and
`IntegralLeviTorus.special` gives a closed torus inclusion with maximal
special fibre since the extended ambient model is reductive.
