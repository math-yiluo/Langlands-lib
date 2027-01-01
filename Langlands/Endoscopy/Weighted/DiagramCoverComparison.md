# Geometric comparison from a pinned cover

`Unramified.PinnedCenters.DiagramData.ofCover` constructs the diagram
input of `DiagramData.compare` from `DiagramCoverTori` and its root
rows. This is a way to use the diagrams of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.7(1) and
I.1.10(5)–(6), pp. 10–14, in the central deformation in II.4.4–8,
pp. 303–309. The construction is conditional on the following data.

* The pinned centers and ordinary projected chart fix the source
  action, Levi cut $M$ and source basis. The twist of the cover occurs
  in that action.
* Over a Galois extension, the first quotient $\pi$ of the cover
  satisfies `StarLifts`. For each Galois automorphism with target star
  operator $j$, there are a source operator $g$ and an automorphism $w$
  whose weight action belongs to the Levi Weyl group. On cocharacters
  $\pi$ intertwines the inverse coweight actions of $wg$ and $j$.
* The two split ranks agree. A basis for the target image lattice and
  identifications with the character lattices of the two pinned tori
  are given. These realize the absolute source roots, the two central
  maps and the pullback on characters as in `DiagramComparison`.

## Construction

`DiagramPinned.starImage` acts through the image of the pinning's
star representation. Continuity gives a finite intermediate extension
whose fixing subgroup lies in the kernel. Its finite index proves
`finiteStarImage`. Every image operator preserves the simple roots.
The invariant Levi directions for the full root set and the invariant
frame for this finite action therefore give `starRoots`, the relative
root set property in that frame.

`StarLifts.compatible` passes from the intertwining on inverse
coweight actions to the forward actions by applying inverses. Pairing
with every source cocharacter then gives the equality of pullbacks
on weights by perfect duality. This verifies the compatibility used
in `DiagramFlats`.

The root table of `Rows` uses the least orbit periods by definition.
`Rows.targetRoots_eq` identifies the target cut with the preimage of
$M$ under the ambient root index of the rows. `Diagram.targetCut`
proves invariance, and `Diagram.vanishing` uses the equal ranks to
give the equivalence of vanishing on the two flats. These supply
the remaining fields of `DiagramData`. Applying its comparison still
requires auxiliary rows, class lifts, matched slices, auxiliary
projected charts and the regular identities for the induced family.
