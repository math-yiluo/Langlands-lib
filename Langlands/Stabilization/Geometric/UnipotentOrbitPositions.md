# Inserting stable labels at Levi and group positions

James Arthur, *A stable trace formula I*, §10, pp. 139–140, rearranges
the sum over Levi data and the sum over ambient data with a Levi in the
endoscopic group. This construction separates the classification of
positions in that rearrangement from the insertion of the stable labels
of §7, (7.3)–(7.4).

`LeviPositions` pairs a class of Levi data with an inner Levi orbit
point and a relative orbit point. `GroupPositions` pairs an extension
class with a point of the outer orbit and a Levi orbit point in the
overgroup. `OrbitPositions` assumes injections of these two lists into
the Levi and flag positions. It records the order and weight comparisons
at the positions, before choosing any individual stable label.

`Labels` inserts a mark and transported label in the fibre at each
position. `products` and `flags` assemble the separate injections. An
equality in the target gives equality of positions, so the position
injection recovers the class and orbit points. On the flag side it
recovers the extension class as well. Within the common fibre the label
injection then recovers the mark and label.

Under `Aligned`, the stable labels at the enlarged level are related to
the ones at the marked product representatives. `geometry` composes the
assembled injections with the inverse parametrizations of the unrestricted
indices. Their label, order and weight formulas transfer all four scalar
comparisons and both label relations to `SourceGeometry`. `product_mem`
and `flag_mem` identify the ranges of the two resulting maps directly
by membership in the individual fibres. These formulas retain the
possibility of omitted indices. No coverage, transfer at the original
places or local extension classification is assumed to follow from
injectivity.
