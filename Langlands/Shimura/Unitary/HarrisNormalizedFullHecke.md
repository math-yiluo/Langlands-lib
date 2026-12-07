# The full similitude pair and normalized section cohomology

This module compares the relative cohomology of the full archimedean
similitude pair with group cohomology with normalized complex section
coefficients. It shows that the comparison is injective and commutes
with the double-coset operators \([U g U]\).

The data are division data `D` with Harris signature charts `C`, a
compact open level \(U\) in the finite adelic points, a character
\(\chi\) of the positive real scalars, and an algebraic representation
`ρ` of the similitude group on a finite-dimensional `K`-vector space
\(W\), where `K` is a field with maps \(\mathbb{Q} \to K \to \mathbb{C}\).
Write \(\tau\) for the real-point coefficient representation
`coefficientRepresentation ρ` on \(\mathbb{C} \otimes_K W\), and
\(W(\chi^{-1})\) for `coefficientCharacterVectors` of the positive real
scalar stabilizer with the inverse character \(\chi^{-1}\). The
cohomology on the source side is `automorphicCharacterLevelCohomology`:
relative cohomology of the full pair `archimedeanPair C` with
coefficients the tensor product of the \(U\)-fixed automorphic forms of
character \(\chi\) with \(W(\chi^{-1})\).

## The case \(W(\chi^{-1}) = W\)

The comparison is built under the hypothesis that every coefficient
vector has the inverse character, \(W(\chi^{-1}) = \top\).

- `mem_coefficientIntertwiners_of_inverse`: a two-sided linear inverse
  of a coefficient intertwiner is again a coefficient intertwiner.
- `coefficientRepresentation_positiveScalar_of_eq_top`: under the
  hypothesis, a positive real scalar \(a\) acts on
  \(\mathbb{C} \otimes_K W\) by \(\chi(a)^{-1}\). This is the inverse
  scalar character hypothesis of `normalizedRelativeToSectionCohomology`.
- `normalizedCharacterTensorInclusion`: the inclusion of \(W(\chi^{-1})\)
  into \(\mathbb{C} \otimes_K W\), tensored with the identity of the fixed
  forms. It intertwines the full pair actions, restricted along
  `actualUnitaryPairInclusion`, with the unitary pair actions on the
  tensor product of the fixed forms with \(\mathbb{C} \otimes_K W\). On
  the group side both actions are the same formula. On the Lie side the
  unitary coefficient action is `unitaryCoefficientLie`, which is the
  coefficient Lie action composed with the same inclusion.
- `normalizedCharacterTensorRetraction`: under the hypothesis the
  inclusion is a linear isomorphism, and its inverse is an intertwiner
  in the other direction. `normalizedCharacterTensorRetraction_comp`
  states that it is a left inverse.

## The comparison

`normalizedFullToSectionCohomology D C ρ χ U e htop hD i` takes a degree
\(i\), a complex linear isomorphism `e` from \(\mathbb{C} \otimes_K W\) to
a normed finite-dimensional space \(V\), the hypothesis `htop`, and the
division hypothesis `hD`. It is the composite of three maps.

1. Restriction from the full pair to the norm-one pair
   (`cohomologyPullback` along `actualUnitaryPairInclusion`).
2. The map induced by `normalizedCharacterTensorInclusion` on relative
   cohomology of the norm-one pair.
3. The comparison `normalizedRelativeToSectionCohomology` with group
   cohomology of `normalizedLevelSections U` of the normalized rational
   coefficient representation `normalizedRationalCoefficientRep τ e`. Its
   unitary differential hypothesis is
   `isHarrisUnitaryDifferential_coefficientLie`.

`normalizedFullToSectionCohomology_injective` proves injectivity. The
positive real scalars act trivially on the tensor coefficients, and so
does their Lie generator (`automorphicLevelTensor_positiveRealScalar`
and `automorphicLevelTensor_positiveRealScalarLie`). Hence the
restriction in step 1 is the linear equivalence
`actualUnitaryRelativeCohomologyEquiv`. The map in step 2 has the left
inverse induced by `normalizedCharacterTensorRetraction`, so it is
injective by `cohomologyMap_injective_of_retraction`. The map in step 3
is injective by `normalizedRelativeToSectionCohomology_injective`.

## Double-coset operators

`normalizedFullToSectionCohomology_hecke` states that for every finite
adelic point \(g\) and every class \(c\),
\[
  F([U g U] \cdot c) = \mathrm{Hk}_g(F(c)),
\]
where \(F\) is `normalizedFullToSectionCohomology`, the action on the
left is that of `automorphicCharacterLevelCohomologyModule`, and
\(\mathrm{Hk}_g\) is `normalizedLevelCohomologyHecke U _ i g`.

The proof follows the three steps. The double-coset element acts on the
full relative cohomology by the cohomology map of the level Hecke
algebra element on fixed forms, tensored with the identity of
\(W(\chi^{-1})\). Restriction commutes with this map by
`cohomologyPullback_natural`. Composed with the coefficient inclusion it
equals the inclusion followed by `normalizedTensorHecke`, since both
act on a pure tensor \(f \otimes w\) by \([U g U] f \otimes w\) (the
private lemma `characterInclusion_hecke`). Functoriality of cohomology
maps (`cohomologyMap_comp`) transfers this to cohomology. The last step
is `normalizedRelativeToSectionCohomology_hecke`.

This module treats only the case \(W(\chi^{-1}) = \top\).
