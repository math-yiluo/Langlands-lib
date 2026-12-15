# Adjacent limits and induction from the Cayley Levi

Let $\mathfrak h$ be a theta-stable Cartan with a real root whose inverse Cayley transform is compact. Write $K_0$ for the resulting compact Cartan subgroup. For three functions $\Theta,\Theta_1,\Theta_2$ on the zero group, `HasAdjacentWallValues` imposes two conditions.

* At regular points of $K_0$, both $\Theta$ and $\Theta_1+\Theta_2$ vanish.
* At each rank-one wall point of the original Cartan for this root, $\Theta=\Theta_1+\Theta_2$ holds in the split wall chart for all sufficiently small tangential coordinates and every positive normal coordinate. The tangential neighborhood can depend on the wall point.

The conditions record the part of a character identity detected by these Cartans. They do not assert equality on all regular points.

## Pointwise support

`hasCartanSplitDimensionSupport_of_ae` starts from a function continuous on the regular set and vanishing almost everywhere there off the conjugates of the full Levi. If the split dimension of a theta-stable Cartan is too small, `finrank_splitPart_le_of_conj_mem_leviSubgroup` excludes every regular conjugate of its points from the full Levi. These regular conjugates form an open set by `isOpen_cartanRegularConjugates`. Continuity and full support of Haar measure turn the almost-everywhere vanishing into pointwise vanishing.

## Construction of characters

`exists_wallLeviSeries_with_adjacent_characters` takes limits of discrete series at a common parameter for chambers differing by a single root flip. Assume connected real points, connected ambient group, nondegeneracy for both chambers, the specified normal coroot generator and regularity on the wall Levi. The theorem produces a discrete series of that Levi in the model of `IsWallLeviSeries`, basic data at zero, and regular characters of its normalized induction and the two limits for a common Haar measure. All three split characters are trivial.

The Levi series comes from `exists_wallLeviSeries`. The compact Cartan makes the zero group the full group. The induction character is obtained by summing finite tempered characters via `basicImaginaryTempered` and `exists_temperedRegularCharacterSum`. For the limits, `connectedNondegenerateLimitIrreducible` gives simplicity of the Harish-Chandra modules. Admissibility gives topological irreducibility, so `IsLimitOfDiscreteSeries.exists_regularCharacterFunction` applies.

`hasAdjacentWallValues_of_wallLeviSeries` works for any such regular characters. The induction formula gives the support condition above, and the nonzero coroot in the split component forces vanishing on the compact Cartan. The two compact character formulas cancel by `hasVanishingCompactCartanSum_of_single_root_flip`. Finally, on a full slice each limit character pulls back to a local regular trace density on the group. The positive ray equality follows from `inducedCharacter_eq_adjacent_of_wallLeviSeries`.
