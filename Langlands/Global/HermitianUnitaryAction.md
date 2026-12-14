# The adelic action on Hermitian triples

`adelicFrameUnitary` is the product of the full isometry groups after scalar
extension to the reals and to the finite adeles of the rationals. The two
components act on the right by inverse evaluation, giving `realUnitaryAction`,
`finiteUnitaryAction` and their measurable product `adelicUnitaryAction`.
Preservation of both Hermitian values follows by pairing a vector with itself.
Continuity of each orbit map follows from `continuous_frameUnitary_eval_inv`.
The rational diagonal acts on diagonal triples by the inverse rational action
by `extendFrameUnitary_extension`.

`discrete_frameLattice` injects the diagonal lattice continuously into a finite
product of discrete groups of principal adeles using `frameRow_lattice` and
`principalAdeles_discreteTopology`. Evaluating on a rational basis now gives a
continuous injection of the diagonal group into a finite power of that lattice.
Thus `isDiscrete_frameUnitaryDiagonal` permits the Borel transversal construction
of `LeftCosetSpace.fundamentalDomain`. Its restriction of any Haar measure is
nonzero by countability and `IsFundamentalDomain.measure_ne_zero`.

`isFrameUnfolding_unitary` specializes `isFrameUnfolding_of_rectangles` to this
action and transversal. It assumes a division algebra with involution of the
second kind, a unit line coefficient, normalized fibers, a bi-invariant Haar
measure of finite covolume and `HasFrameOrbitRectangle` at each level. The
conull orbit and stabilizer volume hypotheses are part of that last condition.
These results derive the action and discreteness inputs internally from the
base change and topology constructions.
