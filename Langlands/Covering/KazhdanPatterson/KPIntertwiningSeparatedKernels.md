# Separated kernels for the adelic intertwining integral

The two arguments `kpArchimedeanIntertwiningArgument` and
`kpFiniteIntertwiningArgument` restrict the inversion-coordinate kernel to
the archimedean and finite places. Their product in the cover is the
original argument of the section. The restrictions of the unipotent lift
only use the coordinates at their respective places, as in
`KPIntertwiningPlaceSplit`. Both arguments are continuous by continuity of
the canonical Borel unipotent lift in the inversion coordinates.

`kpIntertwiningKernel_height_split` applies the multiplicative height
identity of `KPPlaceSetSplit` to the product. If fixed profiles and scalar
coefficients expand the section on these arguments,
`kpIntertwiningKernel_flat_split` expands the flat kernel as a sum of
separated products. Each term has the archimedean profile times the
archimedean height and the finite coefficient times the finite height.
