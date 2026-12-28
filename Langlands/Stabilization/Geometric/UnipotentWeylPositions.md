# Two Weyl enumerations of positions

This construction implements the orbit indexing behind the two counts
in Arthur, *A stable trace formula I. General expansions*, §10, Lemma 10.2,
pp. 133–134, and the rearrangement on pp. 139–140. Positions omit the
stable distribution labels. They may be taken in the two position spaces
of `UnipotentOrbitPositions`.

For a Levi with a datum, `LeviWeylAction.Transport` supplies permutations
of the position space and a projection of the marked translates to the
Levis. Above the original Levi, fixing the position must be equivalent to
fixing the datum under the relative Weyl action. Composing the surjection
from the Levi stabilizer with the identification of the relative groups
gives the quotient used by `PositionOrbit.Fibre.ofQuotient`.

For an extension, `LeviPairOrbit.FlagAction` supplies an indexing of the
Levis of the endoscopic group and a Weyl-invariant projection to the space
of the outer action. The fibre of the marked point must be a single Weyl
orbit. Each outer element must lift to a permutation of the Levis. We take
the subgroup of all compatible pairs of a permutation and an outer element.
The Weyl group maps into this subgroup over the identity. Its action
accounts for the entire marked fibre, giving `Fibre.ofSubgroup`. The
positions obtained are exactly those indexed by Levis whose projection
lies in the marked outer orbit. To prove the reverse inclusion, pull a
Levi back by a lift, move to this preimage by a Weyl element, and apply
the lift. The lifts need no multiplicative choice.

For a `LeviOrbitFamily`, `Actions` adds disjointness of the indicated
classes. `productIndex` and `flagIndex` are embeddings of the two desired
families of orbit coordinates. `product_mem` and `flag_mem` specify their
images before choices of representatives. The construction assumes the
actions and properties above. Identifying the relevant geometric classes,
their weights and their stable labels requires additional data.
