# Density preservation by left regular coordinate fields

Left translation by \(a\) multiplies the right coordinate density by \(|\det\operatorname{Ad}(a)|\). Indeed, it is conjugation by \(a\) followed by right translation by \(a\). Right translation leaves the right coordinate density unchanged.

The family `leftRegularCoordinateFlow` transports left multiplication by \(\exp(-tX)\) into the chart. Its velocity at zero is `coordinateLeftRegularField` for \(X\), as follows from the derivative of the exponential and the chain rule for the inverse chart. When the adjoint determinant has absolute value one, the family preserves the density with the Jacobian of the coordinate change. Differentiating this identity gives `hasZeroWeightedDivergence_coordinateLeftRegularField`.
