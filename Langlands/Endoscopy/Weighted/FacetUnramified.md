# Initial data for an unramified test chart

The origin used for an integral test is attached to the original unramified
pinning. A toral representative on which the test is evaluated may require
a different geometric conjugator. This distinction implements the use of
pinned descent and normalizer corrections in Waldspurger, *Changement de
caractéristique et intégrales orbitales pondérées*, §§1.1–1.5, for the
`LocalLevi` data of `LocalLieFamily`.

`testData P C` keeps the ambient group, pinning and root coordinates of
`C`, chooses root maps with all scalings equal to one using `pinnedCell`
and `C.weylG`, and takes the identity conjugator. No integral model
comparison is needed for this definition.

`exists_realizedBy` extends a realization on the tame field to the separable
closure by normality. The degree-zero reduction of one is one by the
residue formula for the tame grading, since the chosen power at zero is
one and the residue field inclusion is injective.

`testData_matched` assumes a bijection of simple indices preserving the
ambient root labels, common finite action and compatibility of both tame
frames with the same residue quotient. The original pinnings satisfy the
pinned action equations by `LocalLevi.ambient`. For the normalizer
products take the empty word and both torus factors equal to one. Apply
`SameGradedTerm.of_nonzero` to the degree-zero reductions just calculated.
This gives the input to `PinnedInitialStatement`.

`testData_weight` assumes the weight formula for a transport on this
chart. For each tame operator, lift to an absolute Galois element, apply
the formula to the empty word, then use the pinning compatibility and the
matched quotient. Injectivity of the character identification gives the
original finite action on every character.
