# The fractional change of variables from an orthant to a simplex

`orthantToAffineSimplex` sends \(x_i>0\) to \(y_i=x_i/(1+\sum_j x_j)\), the open simplex with all coordinates positive and sum below one. Its inverse is \(x_i=y_i/(1-\sum_j y_j)\).

Write \(c=(1+\sum_j x_j)^{-1}\). The derivative of the map is \(cI-c^2x\mathbf{1}^{\mathsf T}\), so the rank-one determinant identity gives determinant \(c^{n+1}\). Since \(1-\sum_j y_j=c\), the Jacobian cancels the density \((1-\sum_j y_j)^{-(n+1)}\). `SimplexOrthantChangeOfVariablesStatement` records the resulting equality for nonnegative integrals.
