# Standard spherical vectors for the normalized main action

`criticalCoordinates` proves `CriticalCoordinatesStatement`. The proof uses a single nonzero vector throughout the comparison.

First remove the normalizing character to transport the irreducible closed subspace under the assumed \(L^2\) isometry. The image is irreducible for the full linear group by surjectivity of the adelic group isomorphism.

`Coordinates.vector` uses `exists_fixed_openSubgroup` on the original untwisted subspace. The outside subgroups eventually map into this finite adelic open subgroup, by compactness and `eventually_outside_subset`. Enlarge the excluded set until the outside algebra is commutative. The normalizing character is trivial on the compact outside group because this group lies in the norm-one subgroup. Thus the same vector is fixed for the normalized action. Apply `exists_awayCharacter`, restrict by `HeckeSpectrum.local_spherical`, and use Satake surjectivity. At each remaining good place, this gives a single class and the eigenvalue equations for all local transversals.

`Coordinates.transport` sends representatives of \(SgS/S\) to representatives of \(Cj(g)C/C\), where \(C\) is the base compact group. In a product \(k j(g) l\) with \(k,l\in C\), write \(k=j(b)c\) with \(b\in S\) and \(c\) centralizing the image. Move \(c\) to the right and use the representative of \(bgS\). Distinct representatives stay distinct modulo \(C\) because \(j^{-1}(C)=S\).

Apply this to the labelled representatives of `Unramified.MinusculeCosets`. The normalizing character is constant over each double coset. By `standardHecke_cornerAction_eq_sum`, after transport the sum is the smooth spherical action on the image of the fixed vector multiplied by the character on the diagonal. Adelic insertion preserves the sum since it has a left inverse given by projection at the place.

For each lift of the eigenclass and each \(w\mid p\), let \(U\) be the spectrum in the local normalization hypothesis and \(t\) the given spherical spectrum of the transported subrepresentation. Cancelling the nonzero vector shows that the \(i\)-th standard scalar for \(U\) equals \(\tau_w^i\) times the one for \(t\). The scaling and injectivity theorems for the standard scalars give \(U=\tau_w t\) as multisets. Substitution in the product of linear factors gives the required characteristic polynomial for every lift.
