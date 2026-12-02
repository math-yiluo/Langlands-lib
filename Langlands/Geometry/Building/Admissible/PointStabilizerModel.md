# Smooth point-stabilizer models

`MaximalUnramified.exists_smoothPointModel` constructs a smooth affine integral
model whose integral points are the norm-one stabilizer of `B.apartmentMap x` for
`x` in the reference apartment of `IntegerValuationBuildingData`. The base is the
valuation ring of a finite extension of the maximal unramified field, with the
surjectivity and normalization hypotheses of `StabilizerTorusStatement`.

`Langlands.FieldTheory.integerValuationSubring_isDiscreteValuationRing` supplies
the discrete valuation ring instance for the surjective integer valuation.
`IntegerValuationBuildingData.exists_smoothPointModel_of_bounded` works over a
Henselian discrete valuation ring with algebraically closed residue field under
the hypothesis that every norm-one stabilizer is algebraically bounded. An
order-one unit supplied by surjectivity gives the common-apartment and affine
root system results. The norm-one stabilizer of a vertex is then maximal bounded,
so `maximalBoundedIntegralModel` gives its smooth model. For `x`, the finite
vertex fixer approximation applied to `{x}` gives an intersection of vertex
stabilizers that is normal and of finite index in the norm-one stabilizer of
`B.apartmentMap x`. The proof takes the smooth model of the intersection using
`IntegralModel.exists_smoothModel_finset_iInf` and applies
`IntegralModel.finiteIndexEnlargement`.

In the finite-extension setting the valuation ring is Henselian and has
algebraically closed residue by `FiniteUnramifiedExtensionValuation`.
`henselianDiscreteQuasiSplit_of_dimensionLEOne` gives quasi-splitness, so the
centralizer of the reference maximal split torus is a torus. Its character
kernel is bounded by the valuation comparison, and
`isAlgebraicallyBounded_filtration_of_quasiSplit` supplies the root filtration
bounds. These inputs prove boundedness of the norm-one stabilizers.

The model construction specializes the vertex-model, intersection, and
finite-index enlargement route of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Proposition 8.3.1 and Theorem 8.3.2 (pp. 295–296), using the
Library's smooth model operations corresponding to Appendix A, §§A.6–A.7.
