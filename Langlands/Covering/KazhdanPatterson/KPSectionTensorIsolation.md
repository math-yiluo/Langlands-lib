# Isolating a rational power on both split averages

`KPSectionTensorIsolation` asks that a cut at a fixed finite place retain
$x^n$ and give `KPSectionIsolatedPair` for every restricted tensor pair
realizing the cut with scalar-invariant linear factors. This condition
serves the rational orbit extraction in the argument for Theorem 19 of
Flicker and Kazhdan, *Metaplectic correspondence*.

`kpSection_linear_scalar` passes invariance under local scalar $n$th roots
to invariance under rational scalar $n$th roots. The split homomorphism
identifies the translation on the norm-one group with multiplication by
the rational scalar inside the integral. Its image at every place is a
scalar of the prescribed order dividing $n$, so the product is unchanged.
`kpSection_tensorCutAt` identifies the two local restrictions with removal
of the complement on the power and the projection, respectively.

For `exists_kpSectionTensorIsolation`, the two uncut split averages have
compact support by the restricted tensor estimates and
`kpTraceNormalizedSplit_test`. Take the union of the image of the first
support by the power map and of the second by the projection, both viewed
in the adelic general linear group. Isolate $x^n$ in this compact union
by `exists_kpSectionIsolationCut`. By `kpTraceTensorCutAt.assemble`, a
nonzero value after the cut gives a nonzero value before the cut and
membership of the corresponding local power or projection in the cut.
For a rational orbit this yields an adelic conjugate in the compact union.
Conjugation invariance gives membership for the rational representative
itself at the chosen place, so the separation property proves conjugacy
over the number field.
