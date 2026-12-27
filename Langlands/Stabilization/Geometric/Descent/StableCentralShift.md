# Central translation and stable Jordan coordinates

In Arthur, *A stable trace formula II. Global descent formulas*, §2, the central case of the stable sum (2.9) uses the translation of a unipotent label. This module gives a sufficient test-function criterion for that calculation in `StableSum.QuotientFormula`, with the quotient Tamagawa factors. It is a derived comparison in the simultaneous coefficient system.

## Separation of extended labels

`extended_variation` starts with ordinary local variation on the elliptic test space. For each of finitely many extended labels it expands the corresponding linear form in the invariant basis of its semisimple part. Applying variation to the union of the supports of these transfer rows preserves all specified evaluations in the selected allowed part and kills those in every other part. Thus `extended_label_of_evaluation` identifies two labels defining the same linear form as soon as the first is admissible and the character satisfies the Weyl condition. In different parts one can preserve a nonzero evaluation of the first and kill the second. Within one part the basis is injective. The second label need not be admissible in advance.

## Comparison on the central fibre

`StableBase.Term.CentralPresentation` specifies an elliptic transport from the chosen descendant to the ambient setting, together with a rational central translation belonging to the given transfer family. Its point is the chosen lift. The required compatibility says that the ambient stable regular germ of a test equals the descendant germ after central translation and inverse transport of the test. The projection of this bounded point gives `origin` by centrality under a central quotient and preservation of boundedness under the component map.

The Jordan decomposition and the germ transport evaluation lemma give `jordan_test`. Unipotent support implies admissibility on the descendant. Admissibility transports to the ambient group, using the extension defined by the descendant central torus on the source side. Testing on the image of the bijective translation and applying separation now identifies the transported coordinate with the translated ambient label (`coordinate_eq`).

`StableSum.quotientFormula_central` assumes a contributing representative with such a presentation, admissibility of the ambient label, invariance of the invariant forms for the family of translations and the invariant form comparison across the transport. The central fibre calculation reduces the formula to two stable coefficients. Membership in the resolved system fixes both coefficient families by `families_of_mem`. Central covariance translates the ambient coefficient and elliptic transport identifies the result with the descendant coefficient. The construction of the test comparison and the two invariant form identities remains external to this criterion.
