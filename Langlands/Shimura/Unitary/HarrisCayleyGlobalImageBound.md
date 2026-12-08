# Global image bounds from centered Cayley Jacobians

The centered coordinate map uses the Cayley chart at the source point and the chart at its image. Suppose \(T\) is continuous on an open source \(s\) and its centered Cayley differential there has absolute determinant bounded by \(J\). For any measurable extended nonnegative target weight \(g\), `harrisCayleyGlobalImageBound` bounds the product Haar integral of \(g\) on \(T(s)\) by the product Haar integral of \(J(y)g(T(y))\) on \(s\).

The proof first moves the centered differential to any pair of fixed charts containing the points. The chain rule gives the centered differential between two chart transitions. Their determinant factors cancel the coordinate densities on the image and at the source. The two centered Cayley densities agree because both group coordinates are zero. The resulting local image inequalities combine over a countable measurable partition.
