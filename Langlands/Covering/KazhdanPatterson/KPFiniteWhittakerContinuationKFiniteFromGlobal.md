# From the global Whittaker coefficient to the finite coefficient

`KPFiniteWhittakerContinuationKFiniteFromGlobal` states the implication from
`KPEisensteinWhittakerContinuationKFiniteStatement` to
`KPFiniteWhittakerContinuationKFiniteStatement` in the same universe.
It is the compact-finite version of the deduction of Corollary II.2.4 from
parts 1 and 3 of Theorem II.2.3 in Kazhdan and Patterson, *Metaplectic forms*,
§II.2, pp. 120–122. Both ends of this implication use the compact-finite
restriction at infinity.

`kpFiniteWhittakerContinuationKFinite_of_eisensteinWhittakerContinuationKFinite`
specializes the global hypothesis to the number field cover and its rational
splitting. The global statement imposes a condition on the translates of an
Eisenstein section by the archimedean compact subgroup. The submodule used in
`KPFiniteWhittakerContinuationKFiniteReduction` has exactly these sections as
its underlying set by `mem_kpArchimedeanFiniteEisensteinSections`. Extensionality
therefore gives an equality of sets. Rewriting with that equality identifies
both the test sections and the full set passed to `IsKPExceptionalResidue`.
The reduction then applies with the section property of each complex splitting.
