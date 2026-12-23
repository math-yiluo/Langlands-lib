# Compact conjugation on a shifted covering class

The ramified case of Waldspurger §5.4 uses a character of the integral
points of the ambient adjoint torus. For a `ShiftedClass.PinnedChart`,
`multiplier` is the character `leviCoverTorusCharacter` on the intersection
of the rational pinned torus image with the integral subgroup in the
specified model. The covering Levi may have a central torus.

`support` identifies the nonvanishing locus of the Lie factor with the
stable toral class given by the two barred coordinates of the shift.
`ramified_iff` restricts absolute inertia to the splitting field and uses
`PinnedChart.barred` to identify its action with the star action of the
barred pinning. Under the first root comparison, nontriviality of that
action gives `nontrivial` by the integral torus character theorem.

`transform` compares factors for two rational vectors related by
conjugation after applying the covering differential. It gives the
multiplier in the forward direction and its inverse in the reverse
direction. If the multiplier at a point is different from one, `moves`
shows that this point moves every rational orbit in the stable class.
Indeed, membership in the same orbit of the rational covering image
would give equality of the two nonzero factors by rational invariance.

`ramified` assembles `HasRamifiedLieTransformation`. The uniqueness of
the conjugated vector follows from the injectivity of the differential.
The weighted cancellation conclusion requires representatives of the
covering class and term transport for pairs related by the chosen
element modulo the rational covering image. It uses
`ambient_row_cancels_of_levi` on those very representatives.

`ramified_on_face` first chooses a finite unramified splitting field for
the integral torus via `LiePinnedModel.exists_stage`. It applies the
result to every shifted chart whose embedded field contains that field,
using spectral local field data, the given standard face and the
adjoint isogeny. The first root comparison and ramification of the barred
pinning remain hypotheses.
