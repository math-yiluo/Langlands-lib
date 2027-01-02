# Descent and exponents of the positive ray

`fundamentalWeightRay` proves `FundamentalWeightRayStatement` for the given
pinning data. Write $W_i$ for the fundamental weights and $z$ for the sum of
positive coroots. Simple connectedness supplies the integral coroot generation
used in the dual-basis construction of the $W_i$.

First, the sum of the positive roots pairs to two with each simple coroot by
`IntegralWeylVector.pairing_positiveRootSum_simple`. The dual-basis identities
give the same pairings for $2\sum_i W_i$. Equality follows since the simple
coroots span. To compute the sign of $\langle W_i,z\rangle$, the proof writes
each positive coroot in the simple-coroot basis. Its coefficients have one sign,
and their sum is its positive height in the dual base. Thus they are nonnegative.
Pairing with $W_i$ extracts a nonnegative coefficient, and the simple coroot
at $i$ contributes one. This proves strict positivity for every index.

The ordinary Galois action preserves the base and therefore fixes $z$ by
`GaloisPinningData.galoisRepresentation_positiveCorootSum`. The invariant
lattice theorem gives a ground-field cocharacter $\nu$ with $\nu_L=z$. Each
root pairs with $z$ to twice its nonzero height. The resulting regularity gives
containment of the dynamic centralizer in the torus by
`GaloisPinningData.centralizer_le_range`. The reverse containment follows
from commutativity, and the inclusion is a closed immersion.

The Galois action on the character lattice is the weight map of the ordinary
root-datum action. By `fundamentalWeightBasis_aut` it permutes the $W_i$.
Applying `weilBasisCoordinates` supplies the isomorphism, the embedding labels
and the pointwise formula. For each field $E_i$ the proof takes the pairing
with $z$ of the weight labeled by the inclusion $E_i\subseteq L$ and converts
it to a natural number using the strict positivity above. Every other embedding
of $E_i$ extends to a Galois automorphism of $L$. Equivariance of the labels,
invariance of $z$ and invariance of the lattice pairing give the same integer
for this embedding. Hence the single positive exponent $w_i$ works throughout
the $i$th factor.
