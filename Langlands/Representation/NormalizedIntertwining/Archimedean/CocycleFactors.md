# Scalar factors in the archimedean intertwining cocycle

Mœglin–Waldspurger define the normalizing factor as a product of Rankin–Selberg ratios indexed by the inversions of a permutation. If the lengths of two permutations add under composition, the inversion set of their product is the disjoint union of the inversions of the right permutation and the inverse image of the inversions of the left permutation. Applying `prod_permutationInversions_mul_of_length_additive` to each factor product gives the identities for the entire numerator and denominator separately. The inverse image replaces both lists of inducing parameters and both coordinates of the spectral variable by their permuted values.

For a complex block, `complexLanglandsQuotientUnique` turns the two nonzero maps from standard modules into a permutation of their character lists. The contragredient list preserves this permutation relation by `List.Perm.map`. The existing permutation invariance of `complexPairLFactor` and `complexPairEpsilon` then identifies each term in the products for the numerator and denominator.

## References

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Annales scientifiques de l’École Normale Supérieure 22 (1989), 605–674, §I.1, p. 607. [Article](https://www.numdam.org/articles/10.24033/asens.1595/)
- A. W. Knapp, *Local Langlands correspondence: the archimedean case*, Proceedings of Symposia in Pure Mathematics 55 (1994), Part 2, 393–410, Theorem 4 (a), (c).
