# Geometric fibres and the split cameral defect

These lemmas supply the geometry needed to compute the invariant of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollaire 4.9.4,
on individual fibres of the split cameral family. The argument for
reducedness uses the generic étaleness in Lemme 4.5.1. Both results
apply over any field of definition of the point.

## Geometry

`splitCameralFibre_geometry` considers a smooth geometrically connected
curve of relative dimension one with quasi-compact structure map, a
finite flat surjective toral cover étale over the regular open, and a
finite étale surjective splitting cover. The split cameral fibre over
a field-valued point of the generically regular base is Noetherian,
reduced and of Krull dimension one.

The map from the split family to the parameter open is of finite type
by composition of a finite map with the base change of the curve.
After pullback to the point, this gives Noetherianity without a
quasi-compactness hypothesis on the parameter scheme.

Pull the regular parameter back to the point. The identity
`genericallyRegular_pullback` shows that the curve over the field
meets the regular open. The unsplit cover is étale there by base
change. `StratifiedMonodromy.reduced_dim` now gives reducedness and
dimension one for this cover. The split cover projects to it by a
finite étale surjection, so it is still reduced and has the same
dimension by `StratifiedMonodromy.finite_dim`. Finally,
`SplitCameralPairProof.change_parameter` identifies the split cover
formed over the point with the actual pullback of the family.

## Attainment of the defect

`splitCameralFibre_realized` assumes the fibre is reduced. Its finite
type over the field supplies a finite normalization via `normalization`.
By `normalizationAction`, the action on the fibre lifts to this
normalization. Thus the set `fibreNormalizationDefects` is nonempty.
Its infimum in the natural numbers belongs to the set by `Nat.sInf_mem`.
Expanding membership gives a normalization, a lift of the action,
the equivariance identity and equality of the resulting invariant
dimension with the fibrewise defect. Taking the semidirect product
action and `deckCharacterAction` gives the formula for `cameralDelta`.
