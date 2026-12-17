# Stabilizer of a vector in the hyperbolic plane

For a pairing $P$ write `pairingIsometries R P` for its group of
$R$-linear automorphisms preserving $P$. In `extendedFramePair` take every
coefficient $c_i$ to be a unit. Fix $b$ with $a=b+\sigma(b)$ a unit. Then
`planeStabilizerEquiv` identifies the isometry group of the diagonal form
with entries $(a,c_i)$ with the subgroup `planeVectorStabilizer` fixing
$(0,1,-\sigma(b))$ in the ambient space. This is a group
isomorphism on the given modules. It uses no topology.

The construction comes from `planeDecomposition`. In these coordinates
`planeExtension` acts by $(w,r)\mapsto (g w,r)$. The decomposition formula
proves preservation of the pairing, and restriction to $r=0$ gives
injectivity. Conversely, pairing with the fixed vector gives $-ar$ by
`extendedFramePair_vector`. Cancelling the unit $a$ shows that every
stabilizer element preserves $r$, so it also preserves the pairing of the
first components.

`exists_pairingIsometry_prod` proves the last step for any pairing
separating its second arguments. To compare the first components of the
images of $(w,r)$ and $(w,0)$, test against an arbitrary $z$ and use a
preimage of $(z,0)$ under the automorphism. The pairing values agree,
so these first components coincide. The automorphism thus restricts to a
bijective linear isometry on the first factor. For the diagonal form,
`diagonalPair_separates` checks separation with a single-coordinate test
at each index and cancellation of its coefficient.
