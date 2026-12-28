# Residue equivariance of support column coordinates

This is a functorial calculation for the specialization of perverse
columns, motivated by Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Proposition 7.7.4. It concerns the residue representations on
ordinary stalks of complexes and uses the chosen geometric points.

For $g:Y\to X$, `RespectsResidue` asks that a comparison of geometric
fibres on modules intertwine the residue actions along a given
homomorphism from the residue Galois group at $y$ to that at $x$.
`RespectsResidue.compare_inv` applies this to ordinary cohomology. The
ordinary pullback comparison is a morphism of sheaves, so its stalk map
is equivariant by `residueRepresentation_map`. Invert the composite to
compare stalks in the reverse direction.

The two shift comparisons in `pullColumnIso` are also evaluations of
sheaf morphisms, as is the map induced by the chosen isomorphism of
shifted columns. `RespectsResidue.column` composes these identities with
`compare_inv`. For a second base change $j:U\to Y$ preserving the heart,
`openColumnStalk` identifies restriction followed by ordinary evaluation
with evaluation on $Y$. Under residue compatibility for both maps,
`RespectsResidue.open_column` gives the column formula for this restricted
evaluation. The composite Galois homomorphism is the same for all columns.
