# Haar image bounds in Harris Cayley coordinates

## Global image bounds from centered Cayley Jacobians

Let \(G=\texttt{HarrisUnitaryGroup}\,(r+1)\,I\,d\) and let \(E\) be a finite-dimensional real normed space. Give both spaces their Borel σ-algebras and use the product of Haar measure \(\mu\) on \(G\) and additive Haar measure \(\nu\) on \(E\). Suppose \(T:G\times E\to G\times E\) is continuous on an open set \(s\). The source and target Cayley charts center the group coordinate at \(y.1\) and \(T(y).1\), respectively. The real Fréchet derivative in these charts is taken at \((0,y.2)\). Assume the absolute determinant there is at most \(J(y)\) for \(y\in s\), where \(J\) takes extended nonnegative values. For any measurable extended nonnegative weight \(g\), `harrisCayleyGlobalImageBound` bounds the lower integral of \(g\) against the product measure restricted to \(T(s)\) by the lower integral of \(y\mapsto J(y)g(T(y))\) against the product measure restricted to \(s\).

The proof first moves the centered differential to any pair of fixed charts containing the points. The chain rule gives the centered differential between two chart transitions. Their determinant factors cancel the coordinate densities on the image and at the source. The two centered Cayley densities agree because both group coordinates are zero. The resulting local image inequalities combine over a countable measurable partition.

`HarrisCayleyGlobalImageBoundBorelStatement` includes the finite-dimensional, Borel and additive Haar assumptions in the signature of the proposition.

## The Weyl image inequality for Cartan coordinates

Let \(G=\texttt{HarrisUnitaryGroup}\,(r+1)\,I\,d\) be the multiplier-one group and \(E\) a finite-dimensional real normed coordinate space. Use the Borel σ-algebras and the product of Haar measure on \(G\) and additive Haar measure on \(E\). Let \(\tau:E\to G\) have exponential increments \(\tau(a+\delta)=\exp(U\delta)\tau(a)\), with \(\exp(U\delta)\) commuting with \(\tau(a)\). Augment conjugation by a coordinate \(\rho:G\to E\) of the conjugator \(g\). In the translated Cayley chart \(\rho\) is differentiable at \(g\) and satisfies \(\rho(\exp(U\delta)g)=\rho(g)+\delta\) near \(\delta=0\), for the same \(U\). The inverse Cayley chart of \(g^{-1}\exp(U\delta)g\) differentiates to the Cartan tangent expressed in Cayley coordinates. Composing with \(\rho\) and using the translation identity proves that the derivative of \(\rho\) reads the Cartan tangent.

On an open source where the augmented map is continuous, \(\tau(a)\) is regular at every place, and the transported Cartan tangents parametrize the adjoint defect kernel, the augmented map has the Weyl Jacobian. Invariance under inversion and conjugation gives the absolute discriminant at \(\tau(a)\). `harrisCartanCoordinateIntegration` bounds the product Haar integral of a measurable extended nonnegative weight on the image by the integral of its pullback times this discriminant on the source.

`HarrisCartanCoordinateIntegrationBorelStatement` includes the finite-dimensional, Borel and additive Haar assumptions in the signature of the proposition.
