# Gluing the centralizer homomorphism

The split comparison theorem supplies a map extending regular transport
and its conjugation equivariance. Fix that split map. The local operation
`valueInFrame` fixes the Lie point by `sectionAt_fixed` and the adjoint
identity of the Lie frame. It preserves products by `sectionAt_mul` and
multiplicativity of the group frame.

`existsUnique_value` glues these values on arbitrary test schemes. Testing
after restriction to schemes admitting a frame proves naturality, the
stabilizer condition and multiplicativity of the global value. They
form a `SectionPoint.Formula`, so evaluation on the universal input
produces the required homomorphism. Its defining property follows by
using the identity restriction on a framed test.

Two such maps agree on every point after passing to frames and hence
globally by `SectionPoint.ext`. For equivariance, express both sides on
a framed test in split coordinates. Invariance of the characteristic
morphism permits using the same input element at the translated point.
The split equivariance identity then gives the result because the
group frame preserves multiplication and inversion.
