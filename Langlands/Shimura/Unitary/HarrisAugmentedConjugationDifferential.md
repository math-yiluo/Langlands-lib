# The real conjugation Jacobian with Cartan coordinates

The map \((g,a)\mapsto(g^{-1}\tau(a)g,\rho(g))\) records the conjugated Cartan point and the supplied coordinates \(\rho(g)\) of the conjugator. Let \(E\) be the real parameter space, \(S\) the real unitary Lie algebra model, and \(F\) its Euclidean Cayley coordinate space.

Both statements assume that, at the fixed basepoint \(a\), the increment identity
\[
\tau(\delta+a)=\exp_G(U\delta)\tau(a)
\]
holds for every \(\delta\in E\), where \(U:E\to S\) is continuous and real-linear. They also assume that \(x\mapsto\rho(g\,p(x))\) has Fréchet derivative \(B:F\to E\) at zero, where \(p\) is the Cayley point map and \(x\mapsto g\,p(x)\) is the translated input chart.

Write \(y=g^{-1}\tau(a)g\), \(D=\operatorname{Ad}(y^{-1})-\mathrm{id}\), and \(T=\operatorname{Ad}((gy)^{-1})\circ U\). The Cayley tangent equivalence \(P:F\to S\) at zero is twice the Euclidean-to-Lie coordinate map. `HarrisAugmentedConjugationDifferentialStatement` gives the derivative of the centered Cayley map at \((0,a)\) as
\[
A(X,\delta)=\bigl(P^{-1}(-D(PX)+T\delta),\,BX\bigr).
\]
The matrix product rule gives \(-D(PX)+T\delta\) after translating the first output by \(y^{-1}\). The inverse Cayley coordinates contribute \(P^{-1}\). In Lie coordinates \(Z=PX\), the differential is
\[
(Z,\delta)\longmapsto\bigl(-DZ+T\delta,\,(B\circ P^{-1})Z\bigr).
\]

`HarrisAugmentedConjugationJacobianStatement` further assumes that \(y^{-1}\) is regular semisimple at every real place, that \(T\) induces a real-linear isomorphism \(E\simeq\ker D\), and that \((B\circ P^{-1})\circ T=\mathrm{id}_E\). The last identity says that the derivative of the supplied coordinates recovers each parameter increment from its centralizer tangent.

Conjugation by \(P\times\mathrm{id}_E\) preserves the determinant. Two sign changes preserve its absolute value and reduce the calculation to `complementAugmentedDeterminant`. The transverse determinant formula `harrisWeylDeterminant` gives \(\lvert\det A\rvert\) as the product of the absolute Weyl discriminants of the real-place components of \(y^{-1}\).
