# The two pairs of absolute sections in a common chamber

This module derives chamber words for use in the normalization comparison motivated by Mœglin–Waldspurger I.6.3 (13), p. 164. The construction keeps the absolute words and their labels when passing to the new chamber.

`AbsoluteWord.Projected` records the projection of roots, the section law on absolute roots, the resulting fibre products in the cochain torus and the existence of chamber lifts preserving the projection. `Projected.lift` chooses such a lift. `chamber` verifies the two sign conditions for the original restriction, and `inversions` identifies the inversions in transported coordinates with the fibre of the chosen direction.

The four constructors use the absolute Weyl action and the label calculations for the diagram. The two ambient words use the coroot and root lattices respectively. The inner geometric word uses the connected-centralizer projection, the folded coroot formula and the geometric norm evaluation. The inner dual word uses the endoscopic lattice map and its injectivity on roots. Either orientation of the dual norm gives the same inner label. In both inner words the label map includes conjugation by the inverse of the element identifying the two pinnings.

Given the original signed words and these projections, `Words.atChamber` evaluates the two absolute sections at their respective lifts of one adjacent chamber. `Words.chamberWords` then gives the ratio identity for the changed cochain. The realization of the absolute sections, their labels and Weyl actions are inputs to the construction.
