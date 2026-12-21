# Comparing the two Haar lines

The Haar measure factors of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016), I.2.4 pp. 34–35 and I.3.1 pp. 56–57, let one pass from a map in fixed coordinates to a map of tests tensored with measure lines. V.1.2 p. 469 and V.1.3 pp. 474–475 use the same convention over the reals and the dual convention for distributions. The source is `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`. The comparisons here derive from these conventions and the following realizations in the Library.

* [HaarLine](HaarLine.md) models a vector by compatible coordinates in every Haar normalization.
* [HarmonicAnalysis.HaarLine.Basic](../../HarmonicAnalysis/HaarLine/Basic.md) models a vector by a linear form on continuous compactly supported complex functions in the span of Haar integration functionals.

`realization` identifies the first two lines by matching coordinates for Mathlib's `haar`. This uses only local compactness of the Borel topological group. The equivalence sends **every** Haar vector to its integration functional and preserves every coordinate. Thus the auxiliary normalization used to build it has no effect. `realizeTest` tensors with this equivalence. `realizeDist` uses the dual of its inverse to preserve evaluation. `realizeTest_integrate` compares the integral of the transported test to the integral in a fixed coordinate. `realization_pairing` compares the two pairings on all tensors, for any linear family of distributions on a complex test space.

## Proofs

Apply the integration-functional coordinate for Mathlib's `haar` to the two proposed images of $[\mu]$. Both have coordinate `haarScalarFactor μ haar` by `HarmonicAnalysis.HaarLine.coord_vec`. Injectivity gives `realization_vector`. Expand an arbitrary vector in the $\mu$ basis and apply this result to get `realization_coord`. Consequently `realization_eq` permits building the equivalence in any normalization.

`realizeTest_coord` and `realizeDist_coord` apply tensor induction. On test generators use the coordinate equality. On distribution generators the dual of the inverse precomposes the functional with the inverse identification. The Haar vector is therefore taken back to the original vector before evaluation. The two identifications commute with addition, so the assertions extend to every tensor. Now `HarmonicAnalysis.HaarLine.integrate_eq` computes the integral in the common test coordinate, and `HarmonicAnalysis.HaarLine.pairing_eq_coord` computes the pairing in both common coordinates.
