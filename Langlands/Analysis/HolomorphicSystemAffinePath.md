# Holomorphic transport from a varying initial point

For a complex affine map \(b(z)=Lz+a\), transport a linear system with coefficients \(A_i\) along the segment from \(b(z)\) to \(z\). This allows the initial point to share some coordinates with the endpoint, so those coordinates stay fixed during transport. The construction applies on any open parameter set containing the indicated segments.

The pullback coefficient is the sum of \(A_i\) along the segment, weighted by the coordinate differences \(z_i-b(z)_i\). Regard the path parameter as complex and take the derivative in \(z\) before restricting the path parameter to the real unit interval. The resulting derivatives are jointly continuous, giving a derivative of the coefficient path in the supremum norm.

`differentiable_linearPathSolution_uncurry` uses holomorphic inversion of the linear integral operator \(1-T_B\) and continuous linear application to the constant path of the initial value. Evaluating at \(1\) gives `differentiableOn_linearPathSolution_endpoint`. Finally, `linearPathSolution_apply_eq_of_hasDerivAt` applies the fundamental theorem of calculus to a differentiable solution along a real segment and uses uniqueness of the integral equation.

This is the affine-base form of straight-path continuation for the linear system used in Casselman and Miličić, *Asymptotic behavior of matrix coefficients of admissible representations*, §6, pp. 895–896.
