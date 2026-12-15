# The archimedean height orbit in the full group

`upper` embeds the shear of `KPArchShear` at the chosen place. The map
`axis` normalizes the determinant norm of the diagonal giving the selected
height. `move` acts on the full infinite group by left multiplication by
`upper` and right multiplication by `compact`. All three maps are continuous.

The height and the complementary projection are invariant, and the first
projection intertwines the action. The matrix decomposition
`project_decomposition` transported through `mixedInclusion` gives
`exists_move`. Thus the first projection of any element lies on the orbit
of the axis element with the same height. Multiplicity in the definition
of `H` cancels the division by multiplicity in `diagonal`.

For `move_compact`, if $g$ and $n(x)gk$ range in compact sets, so does
$n(x)$ by compactness of the unitary group. The chosen upper-right entry
recovers $x$ continuously and gives a compact bound on both parameters.
The measure identity `integral_move` follows from left invariance and
`map_mul_right_eq_self_of_isCompact` applied to the compact image of the
unitary group. These verify the geometric hypotheses for the exchange
of orbit integrals in `KPHeightOrbit`.
