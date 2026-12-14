# Whittaker criteria on compact-finite sections

`kpThetaWhittakerCriteriaKFinite` proves the compact-finite version of
Kazhdan and Patterson, *Metaplectic forms*, Theorem II.2.5 (p. 122).
The proof applies `kpThetaWhittakerCriteriaKFinite_of_inputs` to the
following three theorems on sections finite under the archimedean compact
subgroup.

* `kpThetaFiniteComponentKFinite` gives isotypy of the residue span at
  each finite place.
* `kpExceptionalResidueKFinite` supplies smooth metaplectic automorphy
  of the given residue values.
* `kpThetaSemilocalWhittakerRankOneKFinite` gives a common linear form on
  the tensor product of local realizations at the chosen finite set of places
  under the local rank-one hypothesis.

The first two inputs suffice for global nonvanishing via the cuspidal piece
at one finite place. For local uniqueness the reduction also uses the third
input to factor the global coefficient, then applies the semilocal argument
to the places dividing the degree of the cover.
