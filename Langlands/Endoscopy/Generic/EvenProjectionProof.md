# Complementary projections for the commutator form

The theorem `evenProjection` proves `EvenProjectionStatement`. The
bracket \(b\) and the operator \(D=b(x,-)\) come from one bilinear map
on the Lie algebra, and \(q\) is the private linear map
`EvenProjection.project`.

The mirror permutation sends each level \(k\) to \(2m-k\).
Consequently the two entries related by the infinitesimal isometry
equation in `EvenShift.mem` are either both kept or both discarded.
This gives a linear idempotent on the Lie algebra. Expanding the
transposed commutator gives closure under brackets.

Take the point supplied by `evenShift`. Cyclicity of trace identifies
the commutator form with evaluation of the bracket against the point.
In particular this form is alternating. To compare the two projected
brackets it suffices to compare entries at successive levels \(i,i+1\)
in the trace formula. Each intermediate index in a matrix product has
level at most \(i\) or at least \(i+1\). In the first product,
projecting the left factor keeps exactly the terms kept by applying
the complementary projection to the right factor. The reversed
product gives the other half of the same identity.

Finally the centralizer assertion of `evenShift` makes the projection
zero on the kernel of the commutator. If the projection vanishes,
all the entries appearing in the adjacent sum vanish.
