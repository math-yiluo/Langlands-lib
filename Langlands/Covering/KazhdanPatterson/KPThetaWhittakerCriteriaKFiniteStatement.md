# Whittaker criteria on compact-finite sections

`KPThetaWhittakerCriteriaKFiniteStatement` is a variant of the two criteria in
Kazhdan and Patterson, *Metaplectic forms*, §II.2, Theorem II.2.5, p. 122 (PDF p. 89).
It uses the same Hilbert-symbol cover of `GL_{r+1}` over the adeles of a number field
`K` as `KPThetaWhittakerCriteriaStatement`, including a primitive `n`th root in `K`,
the inverse-symbol condition on the Steinberg data, the rational splitting, the local
topological hypotheses and an injective coefficient character. The local dimension
predicate is exactly `KPFinitePlaceWhittakerRankSatisfies` of that module.

## Domain and conclusions

For the supplied rational lift `σ`, `KPThetaWhittakerCriteriaKFiniteProperties` uses
`kpArchimedeanFiniteEisensteinSections` throughout. These are Eisenstein sections whose
translates under the preimage of the standard archimedean compact subgroup span a
finite-dimensional space. This choice matches `KPExceptionalResidueKFiniteProperties`.
The chamber identity for `Eis`, meromorphy on `U` and the normalized limit defining
`θ` are required for these sections only. The exceptional quasicharacter `ω`, its real
exponent, root Hecke characters and completed L-functions are unchanged.

* If the local Whittaker spaces are nonzero at all finite places with `|n|ᵥ = 1`, then
  for every nontrivial continuous additive character of the adeles trivial on `K` there
  is a **compact-finite** section whose residue has a Whittaker coefficient that is
  nonzero as a function. This formulates the nonvanishing of the source's `c` via the
  coefficients, as in `KPThetaWhittakerCriteriaStatement`.
* If those spaces have dimension one at all finite places with `|n|ᵥ = 1`, they have
  dimension one at all finite places. The paper also discusses archimedean places.

This is a derived formulation. The restriction on sections and the finite-place scope
of the dimension conclusion specify its relationship to the paper.

## Restriction argument

`kpThetaWhittakerCriteria_of_kFinite` proves that this formulation implies
`KPThetaWhittakerCriteriaStatement`. Each of the three hypotheses on sections restricts
by projecting membership to the underlying Eisenstein section. The same projection
works for the witness of the first conclusion. The second conclusion is independent of
the section domain. This argument uses neither density nor invariance of the restricted
space under arbitrary right translations. The compact-finite statement is a premise
of the implication.

Source `kazhdan-patterson-1984-metaplectic-forms`, SHA-256
`0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
