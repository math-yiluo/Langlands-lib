# Torus matching from a rational tangent vector

This construction provides the Lie coordinates used in the torus comparison of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.4. `DiagramRationalMatch` fixes a normed field extension with continuous structure map over which the torus splits, a root chart, the group bound on the quotient torus, and the rational points and tangent vector. It assumes topological nilpotence and the exponential relation, the centralizer root test at the semisimple part and regularity at the product.

For a rational tangent vector, `DiagramRootChart.tangent` evaluates the differentials of the chart characters. The product rule on dual numbers and constant coefficient one give additivity in the character. The perfect lattice pairing makes `diagramToralPoint` bijective. For semisimple derived data in characteristic zero, `diagramCenters` supplies both bijectivity of the first coordinate map and the splitting of the diagram. Composition gives `exists_unique_first`.

`toMatch` takes these unique coordinates, the splitting, and the general `torusExponential` theorem to form `DiagramTorusMatch` with the original rational data. For the intended application, `DiagramTorusMatch.point_mul` specializes this theorem to the splitting field. This step separately requires finite degree, completeness of the splitting field, an ultrametric norm there and characteristic zero.

For any match in the same chart with the same rational tangent vector, `first_eq` follows by uniqueness. Applying the injective map `secondToFirst` and using the splitting equation on both sides then proves `second_eq`, including both components of the central coordinate.
