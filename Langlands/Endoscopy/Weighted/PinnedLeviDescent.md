# Descent and rational multiplicity in the pinned Levi

Waldspurger, *A propos du lemme fondamental pondéré tordu*, §§5.2–5.4,
pp. 147–154, uses the centralizer diagram to pass to a Levi and a
stable Lie parameter and then counts rational classes over the original
argument. `PinnedLevi.GeometricTarget.Descent` keeps the same lower
Levi throughout the geometric comparison, the integral alignment,
the covering groups and the count.

## Construction

Fix the pinned ambient chart and the correction of its origin. Start
at an integral representative `I` of the compact argument and an
unramified diagram `Q` at its torsion factor, as in the integral branch
of `GeometricTarget.compact`. Work with the geometric description `Row`
of the original coefficients, the regular lift in the reference tori,
the Lie and root data, the original Borel comparison and the prescribed
parabolic lift `q`. The centralizer identifications are required for
the possible choices of the rational base. The chamber, quasi-split,
twist, projection and regularity tests are those of the original face
construction. The numerical hypothesis here is `WaldspurgerGroupBound`
for `D.G`.

`exists_descent` assumes Levi realization, geometric alignment,
unramified coordinates, matching classes, common classes, removal and
diagram existence. It uses the geometric class and centralizer Levi
theorems directly. First recover the original row model and choose the
rational base by `Target.exists_base`. Apply the original direction
construction with the two centralizer root identifications. This gives a
position over `q`, a first matching and a comparison for every realization
of its lower face. The construction uses `DiagramMatchingConstruction.of_components`
for the upper and lower Levi subgroups, the preimage equality, the
shift and the common family. Integral realignment preserves the position.
Use the comparison at the **new** lower face for `CommonTwists.exists_covers`.
The result stores the two subgroup preimages of `OriginalFace`, its inner
isomorphism and commutative square, the integral position and the
refinement for the covering group. This makes the geometric identification
available for the family actually used to count.

## Parameter and fibre

`parameter` pairs a stable Lie class with the central Lie coordinate.
`parameter_iff` uses uniqueness at the logarithm of the integral
representative. `transfer` applies `diagramIsogeny` from the first
simply connected datum to the second. Its inverse push is specified
by `IsDiagramIsogeny.project`. The splitting witness comes from the
parameter property. The transported central element then specializes
the descent property to this splitting and isogeny, giving the rational
realization including the transported toral point.

`matches_iff` identifies the geometric equation with the diagram locus
by restricting the integral realization along the rational Levi inclusion
and using `I.locus`. The map `point` takes a surviving twist and a
rational class in the smaller Levi to the rational product of the
exponential and torsion coordinates. `same_twist` follows by including a
Levi conjugacy in the ambient space and applying separation of twists.
The fibre is defined by rational Levi conjugacy of the products.

For a point in the image, `at_point` proves that the fibre size times
the index of the neutral subgroup in the full rational Levi centralizer
is the number of surviving twists. It also gives the quotient formula
and nonvanishing of the index. For any geometric match, `multiplicity`
allows the additional possibility of an empty fibre, in which case every
ambient conjugate misses the unit. Thus `at_unit` gives the same exact
count for every match with an ambient conjugate in the twisted unit.
All three calculations use `LeviMatchingFibre` with the recovered row
model and the change of representative equality. No additional choice
of a rational conjugacy representative enters the denominator.
