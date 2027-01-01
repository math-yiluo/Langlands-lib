# Interpolation with full central character and varying inputs

This is a local construction for Arthur, *A stable trace formula III*,
§3, pp. 28–29 and 37–39, equations (3.2′) and (3.9). At height `b` the
compact input is given by a linear map `q b` into a space `S` of compact
orbital classes. The space of initial tests `A` can thus carry a central
character even when the compact classes have been cut to one height.

`BoundedOver m T` asks for a compact bound in the stable parameter space
on the nonzero values of the modified row over heights in `T`, for each
test. `boundedOver_of_recursion` derives this on a height section from
compact support modulo the lifted centre for the initial weighted rows.
The compact recursion and stable subtraction pass support to the modified
row. A point of its support has the prescribed parameter, so
`compact_parameters` gives the required compact bound on the section.

For `compact_sliced`, assume compact germs on a separating locus (the
gluing step itself does not need separation), the regular row formula,
admissibility for the stable compact modification, the bound above and
the indicated character laws. The modification formula identifies the
sum of the row and the correction with the modified row. `glue_slices`
realizes this sum over the section. The character law for the modified
row then gives a representative compact modulo the full centre, using
the smooth character, compact central fibres and compatible heights.

`exists_sliced` subtracts the linear correction from these representatives.
Separation proves linearity of the result by testing on the original
regular row. Equivariance on that locus extends to all regular arguments
and yields membership in the full central orbital space. Adding back the
correction gives a linear compact variant. The regular and singular
identities from `LocalAuxiliarySlices` apply to the resulting map
\(\epsilon\), in particular
\[
  \delta(\epsilon(f)_b)=I(\operatorname{heightPart}_b\delta)(q_b(f))
\]
for every stable geometric distribution \(\delta\).

The full character here uses `h : H.HeightComparison D`. Each projected
height in the interpolation can involve several full heights modulo the
kernel, with a finite set of representatives for that height.
