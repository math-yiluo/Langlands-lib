# Finite covolume under hyperbolic splitting

Suppose a rational linear equivalence $e$ from a diagonal block plus a
hyperbolic plane to a diagonal space carries `extendedFramePair` to
`diagonalPair`. For a finite dimensional rational coefficient algebra,
`hasFiniteHaarDomain_diagonal_of_plane` transfers finite covolume of the
rational isometries in the product of the real and finite adelic groups
from the extended form to the diagonal form.

This transfer follows from `HasFiniteHaarDomain.map`. To construct its
topological group isomorphism, `pairingIsometryCongr` first conjugates
isometries along a pairing-preserving linear equivalence, with the inverse
coming from the inverse equivalence. For finite free modules over a
topological commutative ring both maps are continuous by
`continuous_pairingIsometry_hom`, since evaluation of a conjugate is
evaluation at a fixed vector followed by a continuous linear map.

`hyperbolicSplittingOver` extends $e$ to a rational scalar algebra $S$
using `planeTensorEquiv` and `diagonalTensorEquiv`. On pure tensors it
sends $s\otimes x$ to $s\otimes e(x)$ in distributed coordinates. Applying
`diagonalPair_tmul` and `extendedFramePair_tmul` and extending in each
variable proves preservation of the pairing. Testing the conjugation
identity on pure tensors shows that it commutes with extending a rational
isometry. Thus the product of the two conjugations for $S=\mathbb R$ and
$S=\mathbb A_{\mathbb Q,f}$ maps the rational subgroup onto the rational
subgroup, as required.
