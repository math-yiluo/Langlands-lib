# Restricting equisingular germs to ambient regular rows

`regularEquisingular` treats a strongly regular Levi point whose image
is strongly regular in the ambient space. To prove `EquisingularClass`
for its rational orbit, `class_equisingular` transports both regular
models along twisted conjugation, using `LeviCoordinates.j_conj` for the
ambient model. The Levi model gives semisimplicity at each conjugate.

For the ambient model, `centralizer_in_levi` carries out the cocharacter
argument of `LeviCoordinates.centralizer_map_eq` on all test schemes.
Take an invariant central cocharacter of the Levi defining the parabolic.
The Levi adjoint action fixes it, so `leviSquare` makes its image factor
through the full ambient centralizer. Strong regularity makes this
centralizer commutative. Its points on each test scheme therefore commute
with the cocharacter after every base change. Since the Levi represents
the centralizer of the cocharacter, the full ambient centralizer factors
through the Levi. Restrict this factorization to the identity component
to obtain the required morphism.

A test vanishing on the rational orbit has zero weighted orbit function.
In the character branch defined by descent, this follows by evaluating
on coset representatives. In the other branch it holds by definition.
The normalized orbital integral is thus zero. This gives support on one
rational orbit, with a single representative witnessing both geometric
and ambient regular support. Each point of the orbit lies over its own
semisimple part by taking the unipotent factor to be the identity. This
gives membership in `sourceOver` for the orbit, hence in the corresponding
summand of `equisingularSupport`.

Finally `eval_near` shows that evaluation at an index annihilates tests
vanishing near its parameter, since every neighbourhood of the parameter
contains it. For a parameter neighbourhood containing that parameter,
the evaluation therefore belongs to the associated `geometricAt` summand
of `supportedOn`. This proves convergence from `regularNear` to
`nearClasses`. Restricting to ambient regular indices and using the
support membership above gives convergence to the filter `GermCentre.near`
on the equisingular domain.
