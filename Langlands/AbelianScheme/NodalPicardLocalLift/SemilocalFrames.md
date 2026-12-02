# Frames near finite fibres

`exists_isFreeGenerator_near_finite` gives a frame of an invertible module
on an open neighbourhood of a finite subset of a single affine open `U`.
Here a free generator over an open is a section whose restriction generates
freely over every smaller open.

For a point of `U`, choose a generator on a principal open containing the
point. Multiplying it by a power of the defining element gives the
restriction of a section over `U`, by
`exists_map_eq_pow_smul_of_isAffineOpen`. The factor is a unit on the
principal open, so the section still generates near the point.

The proof then constructs a section `s` over `U` that generates near each
point in the finite set, by adding one point `y` at a time. If `s` needs a
correction at `y`, choose a section `m` over `U` that generates near `y`.
Choose a basic open containing `y` and avoiding the closure of the
previous points that do not specialize to `y`. Its defining section `a`
has unit germ at `y` and nonunit germ at those previous points. The
correction is `s + a • m`. Near `y`, in the frame given by `m`, its
coefficient at `y` is a unit plus a nonunit in the local ring. At each
previous point that does not specialize to `y`, its coefficient in the old
frame is `1` plus a nonunit. These coefficients are units at the
respective points, and the proof uses their basic opens to get generating
neighbourhoods. The previous points specializing to `y` belong to the
generating neighbourhood of `y`. The generating property is local, so
the restriction of `s` to the union of the resulting neighbourhoods gives
the required frame.

For a finite morphism `f : X ⟶ Y`, `exists_isFreeGenerator_preimage`
applies this result to the finite fibre of a point of `Y` inside the affine
preimage of an affine neighbourhood. If the frame is defined on `V`,
closedness of `f` makes `Y \ f(X \ V)` an open neighbourhood of the target
point with its entire inverse image inside `V`. Finally,
`exists_frames_preimage` intersects the neighbourhoods for a finite
family of finite maps and restricts the frames to the inverse images of
that intersection.
