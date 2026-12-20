# Compact support and normalized cosets on a closed Lie orbit

Let \(G\) be an affine group of finite type over a nonarchimedean local
field \(F\), equipped with a smooth integral model \(M\). Write \(L\)
for its Lie algebra with the module topology and \(L_M\) for the Lie
lattice. For \(x\in L\), assume that the rational adjoint orbit of \(x\)
is closed in \(L\). Then
\[
  \{G_x(F)g \mid \operatorname{Ad}(g^{-1})x\in L_M\}
\]
is compact in the left quotient of \(G(F)\) by the stabilizer.

In `RationalLie.compact_orbit_lattice`, a basis adapted to the lattice
from `UnipotentHaar.exists_basis_lattice` supplies a linear homeomorphism
with a finite power of \(F\). This gives the Hausdorff and local
compactness hypotheses for `RationalLie.closedOrbitEmbedding` from
`CoverIntegrability`. The continuous action and the topology of the
rational points then give a closed embedding of the quotient in \(L\).
The displayed set is the inverse image of the compact lattice under this
embedding. Closedness of the orbit is a hypothesis throughout, in
particular in positive characteristic.

For a local Lie family, `LocalLieFamily.ClosedOrbit` imposes this
condition on one representative of a rational class at a regular
parameter. The support of the weighted unit is contained in the displayed
set since its indicator factor vanishes outside that set. Combining this
bound with `weightedUnit_mul_integral` from `WeightedCount` gives
`LocalLieFamily.unitCosets`, an instance of the counting data of
`PrimeCount` with \(K=M(\mathcal O_F)\) and any specified largest compact
subgroup of the stabilizer.

In `standardCosets` the standard measure condition supplies such a
subgroup with mass one. The ambient Haar measure gives mass one to \(K\)
by `RationalLie.groupHaar_self`. Together with separation and second
countability of the rational points this proves
`standardCosets_normalized`, so the count can be used in
`LieSumData.UnitCosets.Normalized.unitTerm_eq`.
