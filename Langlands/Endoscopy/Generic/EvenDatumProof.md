# Proof of the pinned datum formulas

The theorem `Langlands.Endoscopy.Generic.evenDatum` proves
`EvenDatumStatement` of `Langlands.Endoscopy.Generic.EvenDatum`: for the
rational even special orthogonal group `evenPoints m d` over a
nonarchimedean local field of characteristic zero, the reindexing map
`evenModel m d` onto the pinned matrix model is a homeomorphism; the pinned
upper unipotent subgroup `evenUnipotent m d` and the block lower triangular
subgroup `evenOpposite m d` are closed; their membership conditions are
expressed through the rational `level` function; and the pulled back
Whittaker character `evenWhittaker m d ψ c` is locally constant and given by
\(u \mapsto \psi(c \sum_i u_{\mathrm{left}(i),\mathrm{next}(i)})\).

## The homeomorphism

`evenModel` reindexes matrices along the coordinate equivalence
`Comparison.coordEquiv` of `Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof`.
The lemma `EvenDatum.entry` records that evaluating the reindexed matrix at
the images `coord m i`, `coord m j` of two axes recovers the entry
\(g_{ij}\); this gives injectivity. For surjectivity,
`Comparison.exists_rep_eq` supplies, for a point of the model, a rational
special isometry with that image; its matrix preserves the Gram matrix and
has determinant one, so it lies in `evenPoints m d`. The map and its inverse
(the inverse of the resulting multiplicative equivalence) are continuous
because each matrix entry, of an element and of its inverse, is a continuous
function of the corresponding entry on the other side.

## The two subgroups

The private lemma `upper` translates membership in the pinned upper
unipotent subgroup into the identity conditions
\(g_{ij} = \delta_{ij}\) whenever `position m j ≤ position m i`. Passing from
`position` to `level` merges exactly the two middle axes \(p\) and \(q\), so
`mem` needs one further entry, \(g_{pq}\). The private lemma `middle`
obtains it from the invariance of the symmetric pairing `pairing m d` on the
columns \(p\) and \(q\): both columns vanish on the right isotropic axes and
the middle part of column \(p\) is \((1,0)\), so the pairing of the two
columns is \(2 g_{pq}\), while the pairing of the basis vectors \(e_p\) and
\(e_q\) is zero. Hence \(2 g_{pq} = 0\), so \(g_{pq} = 0\). The membership
condition for `evenOpposite` is its definition by block lower triangularity
in the levels.

Closedness of the unipotent subgroup follows by pulling back the closed
upper unipotent subgroup of the model along the continuous map
`evenModel`; closedness of the opposite subgroup follows from
`isClosed_setOfPred_blockTriangular` and continuity of the matrix entries.

## The Whittaker character

`EvenDatum.char_val` expands the product of the pinned coordinates in the
additive copy of the field. The index `next i` has position \(i+1\),
including when it is the first middle axis, so the character equals the
scaled additive character evaluated at
\(\sum_i u_{\mathrm{left}(i),\mathrm{next}(i)}\). The scaled additive
character is locally constant by
`isLocallyConstant_of_continuous_addChar`, and its composite with this
continuous sum of entries is locally constant; local constancy descends
from complex values to units because `Units.val` is injective.
