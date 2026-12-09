# Odd normal derivatives for the \(U(1,1)\) Lie orbital integral

For a singleton index type and signature \((1,1)\), let \(W_\mu(F)\) be the
Lie orbital integral of the smooth compactly supported test \(F\), weighted
by the linear Vandermonde. The normal to the equality of the two eigenangles
is \(v=(1,-1)\).

`unitaryRankOneNormalSquareTest` chooses an operator \(T\) on the ambient test
space with \(W_\mu(TF)=\partial_v^2 W_\mu(F)\) as smooth germs at regular
angles. The proof writes \((X_0-X_1)^2=e_1^2-4e_2\), where \(e_1,e_2\) are the
elementary symmetric polynomials, and applies the characteristic-coefficient
radial calculus in `UnitaryLieHigherRadial`. The two coordinate germ
derivatives differ by the germ derivative in direction \(v\).

`tendsto_unitaryRankOneOddDerivative` shows that, for Haar measure of trace
scale one, \(\partial_v^{2j+1} W_\mu(F)\) tends through all regular angles to
\(-(2\pi)^3 i(T^jF)(0)\) at zero. Iteration of the germ identity transports
the first \(2j\) normal derivatives to \(T^jF\). Evaluating a power of the
germ derivative gives the iterated Fréchet derivative with each direction
equal to \(v\). The first derivative limit from `UnitaryRankOneCollisionLimit`
then applies to the smooth compactly supported test \(T^jF\).
