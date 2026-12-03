# Strong indecomposability from the highest derivative

`generalLinear_stronglyIndecomposable_of_highestDerivative` uses the
positive level of the mirabolic restriction. Homogeneity makes the
order-\(k\) derivative nonzero for every nonzero invariant subspace,
where \(k\) is the ambient level. The order-\(k\) derivative is exact by
`LevelCalculus.mapsShortExact_mirabolicDerivativeOfOrder` and
`Mirabolic.minusExactness`.

If two invariant subspaces meet in zero, the second injects into the
quotient by the first. The derivative preserves that injection, and the
image of the derivative of the first subspace is the kernel of the
derivative of the quotient map. The two derivative images therefore
meet in zero, which contradicts strong indecomposability of the
highest derivative. Each subspace invariant under the full general
linear group is invariant under its mirabolic subgroup, so the
intersection property holds for the full action.

This is the implication from homogeneity and strong indecomposability
of the highest derivative in Zelevinsky (1980), §5.4, printed p. 188.
The retained source is `zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)
