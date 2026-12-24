# Regular blocks for a real K-space

This module relates the real K-space matching coefficients of `KMatching` to the finite inversion of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2, I.4.9 and I.4.13. All columns retain the component of their rational representative. A row includes an elliptic datum and a regular target point at which the matching equations of all components apply.

## Coefficients

In a component, `transversal` is the finite set chosen in the norm data. `factorAt` evaluates the zero extension of the factor, `determinantRoot` takes the square root of the absolute twisting determinant and `centralizerIndex` is the index of the neutral subgroup in the rational centralizer. The index is positive, and on the transversal the factor is nonzero since each representative belongs to the matching locus.

`Component.coefficient` evaluates the sum of singletons defining the component matching row. The tags of the different components are disjoint. Applying `ArchOrbital.Family.coeff_apply` therefore proves `KDiagram.row_coefficient`. For a tagged point $p$ and a row $\delta$ the coefficient is zero outside the corresponding transversal. On the transversal it equals

$$\operatorname{rowRoot}(\delta,p)\,\operatorname{rowFactor}(\delta,p)\,\operatorname{columnIndex}(p)^{-1}.$$

## From the representatives to the forward equation

`Presents` records a list of distinct columns exhausting the tagged representatives of a row and identifies the root, factor and index of a block separately. `exists_block` constructs a block for a family of rows with a common list of representatives. It assumes equal cardinalities, a nonzero determinant root in each row agreeing across the listed columns, and translations of the row set separating any two distinct columns by their factor ratios. Nonvanishing of the factors and positivity of the indices follow from the component constructions.

`enumerates` uses the zero case of `row_coefficient` for support containment and its other case for equality on each column. Thus `rows_of_presents` gives the forward row hypothesis of the elliptic image argument. This calculation uses the supplied normalization and transversal data. It does not establish the existence of a common list or the translation condition for arbitrary norm data.
