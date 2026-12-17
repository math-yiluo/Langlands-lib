# Geometry of the marked family

This module proves the geometric prerequisites for `StratifiedMonodromyStatement`, including the existence and uniqueness of the lift of the mark.

`reduced_family` works over an arbitrary change of parameters. The cover is projective by finiteness and projectivity of the underlying curve, and flat by composition and base change. On each residue field fibre the curve is integral by smoothness and geometric connectedness. The marked point ensures that the étale open is nonempty. Its inclusion is schematically dominant since the curve is integral. The inverse image in the cover remains schematically dominant by flatness and is reduced by smoothness, so the whole fibre is reduced. Its dimension is one. Indeed, a finite flat surjection preserves dimension by incomparability of points in a fibre and lifting generalizations.

`smooth_open_iso` restricts a simultaneous normalization to an open smooth over the parameter scheme. On residue field fibres the resulting map is finite birational over a normal scheme and is an isomorphism. The source is smooth over the parameter scheme as an open of the normalized family. The fibrewise isomorphism criterion therefore applies, even when the parameter scheme is nonreduced.

`regular_iso` applies this to the pullback of the marked étale open. A section with image there lifts by the inverse isomorphism. Every lift factors through the same open upstairs, which gives `existsUnique_lift`.
