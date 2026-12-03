# Composition of restriction of scalars on specialization cones

For coefficient morphisms \(a:\Lambda\to\Lambda'\) and \(b:\Lambda'\to\Lambda''\), the
restriction exchange of the functorial specialization cone for the composite coefficient
map agrees with restriction first along \(b\) and then along \(a\). `specializationConeRestriction_comp_hom₃` gives this relation
on the third vertices, through the canonical composition isomorphisms of the restrictions.

The proof starts with the composition of commutations of restriction with ordinary direct
image in `WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsComp`. Pasting
mates gives the corresponding composition for pullback and then for the target of the
specialization unit. The derived composition isomorphism is computed on cochain complexes,
so the derived cone pasting law applies to these squares.

When \(j\) is weakly étale, `specializationConeThirdRestrictionIso` evaluates the restriction
isomorphism at the third vertex. Transposing the inverse of this isomorphism proves `specializationConeExtendScalars_comp_hom₃`. The two composition comparisons
for derived extension of scalars are the conjugates of those for derived restriction of
scalars. This proof uses arbitrary coefficient maps, including those for which extension of
scalars is non-flat.
