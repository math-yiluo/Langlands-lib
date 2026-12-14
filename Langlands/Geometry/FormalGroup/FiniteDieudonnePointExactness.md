# Exactness on affine test points

Assume affine reconstruction for finite commutative groups of $p$-power
exponent. For a test algebra of characteristic $p$, `affineEquiv` identifies
scheme points with covector-valued points of the primitive Dieudonné module.
The convolution identity goes to zero by primitive evaluation, and
postcomposition with a group map goes to precomposition with its pullback.

For an affine fppf short exact sequence, `DieudonneCovectorLeftExact` gives
injectivity and middle exactness on the contravariant modules. Injectivity
on affine points for the subgroup inclusion gives injectivity of
precomposition on Cartier series points. The detection theorem of
`FiniteDieudonnePoints` implies surjectivity of the pullback. This proves
`finitePullback_exact_of_fppf`.

In the reverse direction, precomposition with a surjection is injective.
A point annihilating the kernel descends through a surjective linear map
by `LinearMap.liftOfSurjective`. The two operator identities descend by
surjectivity as well. Transporting these statements along `affineEquiv`
proves injectivity and the kernel identity on affine tests, with the zero
algebra handled by uniqueness of points. These two conditions do not
include the fppf local lifting condition.
