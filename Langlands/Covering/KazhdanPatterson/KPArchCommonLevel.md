# A common right level for the finite adelic factors

`KPArchRadial.HasLocalRightLevels` asks for an identity neighborhood at
each place that fixes all local tests on the right. Almost everywhere the
specified subgroup must itself fix every test. In particular the exceptional
set is uniform across the family. `HasLocalRightLevels.of_single` handles a
family varying at just one place. It uses the uniform neighborhood there,
local constancy and compact support for the fixed factors, and invariance
under the specified levels almost everywhere for one reference member.

`HasCommonRightLevel` means that a single compact open subgroup fixes every
member of a family on the right. Membership gives local constancy on each
left coset of the subgroup. With compact support, `hecke` then regards
each test as an element of the Hecke algebra for a prescribed measure.

The proofs of `finiteLinearTensor_level` and `finiteCoverTensor_level` use
the interiors of the common local stabilizers. They contain the open levels
at almost all places. On the linear group pull the resulting open coordinate
box back along the finite inclusion. On the cover take its open image under
the assembly of local lifts and restrict to the purely finite subgroup. At
infinite places the box is chosen small enough that an element above the
identity must be the identity. Thus a lift of a small purely finite element
acts trivially at infinity. `finiteCoverExtension_eval` and the genuine
restricted product evaluation law reduce the remaining invariance to the
finite coordinates.

In either case the resulting identity neighborhood contains an open
subgroup, using the local homeomorphism to the finite linear group in the
covered case. Intersecting the neighborhood first with a compact neighborhood
makes the subgroup compact because open subgroups are closed.
