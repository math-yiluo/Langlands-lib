# A real orbital integral criterion for archimedean powers

`RealSpinOrbitalIdentity m c` formulates a sufficient local comparison on
$G=\mathrm{GL}_m(\mathbb R)$ for the real spin model with determinant
twist $c$. Take any pair $(f,u)$ satisfying `IsAbelPair` and any $x\in G$
with a complex diagonalization having eigenvalues $z_i$ with pairwise
distinct squares. Write $b$ for `kpTraceRealRootSign` of this list,
$S_{c,b}$ for `realSignedSquare c b`, and $D$ for `weylDiscriminant`.
The condition asks that
$$
 \sqrt{|D(x)|}\, O_x(f)=\sqrt{|D(x^2)|}\, O_x(u\circ S_{c,b})
$$
for every regular right invariant measure on the left quotient by the
centralizer of $x$. Both orbital integrals are ordinary integrals on the
same quotient.

`kpTraceArchPowers_of_spinOrbitalIdentity` proves that this condition
for every $m\ge 2$ and $c\in\mathbb Z$ implies `KPTraceArchPowersStatement`.
The condition itself is a hypothesis of this implication.

The proof transports an Abel pair from the pullback cover at a real place
to the real spin model. Triangular entries and the compact spin action
are preserved by the defining isomorphism. The real linear coordinates
recover the given complex embedding upon complexification, and isometry
of the completed embedding identifies the local Weyl multiplier since the
place has multiplicity one. Separability of the characteristic polynomial
of the rational square gives the required injectivity of $i\mapsto z_i^2$.

The isomorphism on linear groups induces a homeomorphism of centralizer
quotients intertwining right translations. Push forward the given regular
invariant measure and apply the local comparison. The transport formula
`orbitalIntegral_map_quotientEquiv` and the signed square formula
`coverOrbitalIntegral_realSignedSquare` give the desired arithmetic
comparison. Scalar translation, central averaging and the reduction to real
double covers then give the stated implication.
