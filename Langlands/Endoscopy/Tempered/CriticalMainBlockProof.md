# Transport to an arbitrary joint display

`BlockVectors.discreteBlocks` starts with a nonempty main selection for a pair. Its definition supplies an irreducible subrepresentation \(W\) and a nonzero fixed vector \(x\) in it. Apply `BlockVectors` to this very \(W\) to get the block and a second fixed vector \(y\).

Reconstruct the adelic levels from the display's outside subgroup. Enlarge the excluded set to contain the levels of both vectors and the finite exceptional set of `OutsideAlgebra.exists_sphericalOff`. At that level the outside algebra is commutative. The normalized action preserves the inner product, and both vectors are still fixed by the smaller subgroup. Thus `exists_awayCharacter` and `hasSphericalCharacter_iff_away` give one spherical character on the fixed vectors of \(W\).

Outside the enlarged set take a transversal for a local double coset. Its image under the insertion at this place is a transversal at both outside levels used on \(x\). The two sums on this nonzero vector identify the displayed eigenvalue with the common character. The same character on \(y\) equals the block eigenvalue by the vector hypothesis at almost every place. Injectivity of the local Satake evaluation now identifies the two Frobenius classes. The polynomial identities for all lifts transfer along this equality, proving `HasBlock` at the displayed pair.

For `criticalMainBlock`, one multiplicity in the assembled seed exceeds one, so its cardinality exceeds one. Apply `HeckeParameter.Rigid.separatesBlocks`, `HeckeLevi.empty_of_nonsimple` and `HeckeLevi.main_sum_zero` to the resulting description of the discrete labels.
