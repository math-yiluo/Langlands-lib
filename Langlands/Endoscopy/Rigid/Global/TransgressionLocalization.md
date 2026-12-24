# Localization of transgression

Kaletha, *Global rigid inner forms*, §3.6, gives the localization diagram
following (3.19) and the extension diagram (3.20). For abelian coefficients
one can extend the former diagram one step to the right using the
transgression of (3.18). This module derives that square from (3.20).

For a local extension `W` and an invariant algebraic homomorphism `g` from
its band into an abelian Galois module, `localTransgression W g` is the
class of the normalized two-cocycle obtained by applying `g` to a local
factor set. The subgroup `D` specifies the allowed image. Algebraicity
makes `g` locally constant and the factor set is continuous.
`localTransgression_eq` computes the same class with any normalized
continuous section. Applying `g` to the change between the sections gives
the required locally constant one-cochain.

Let `L` be a localizing map from `W` to a global extension `E`. Write
$d$ for the decomposition map, $\ell$ for the map on bands, $s$ for a
local section and $a$ for a global one. Write $L(s(\sigma))$ uniquely
as $b(\sigma)a(d\sigma)$, using the inclusion of the global band implicitly.
Computing a product in the two coordinate systems gives
\[
\ell(c_s(\sigma,\tau)) b(\sigma\tau) =
 b(\sigma)\,{}^{d\sigma}b(\tau)\, c_a(d\sigma,d\tau).
\]
This is `LocalizingMap.factorSet_eq`. The cochain $b$ is continuous.
Applying the global invariant homomorphism and then the coefficient map
makes it locally constant. Equivariance identifies the action on the
right with the local Galois action. The resulting equation proves
`localization_transgression` in `DiscreteH2` with the positive factor set
convention. The comparison assumes a lift `L` and requires no uniqueness
of such lifts.
