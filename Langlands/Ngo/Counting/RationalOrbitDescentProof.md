# Descent of a translated integral orbit

`rationalOrbitDescent` proves `RationalOrbitDescentStatement`, the change of rational representative in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2, pp. 145–146. The proof treats the model of the acted-on scheme directly. It requires a separated structure map and does not require the scheme to be affine.

Write \(j:F\to E\) for the field embedding, \(R,A\) for the two integer rings and \(b:A\to E\) for the inclusion. `lift_integer` factors the restriction of the coefficient endomorphism \(\sigma\) through the image of \(b\), then inverts the isomorphism onto that image. Its fixed elements in \(A\) are precisely the image of \(R\). Indeed, a fixed element maps to some \(j(c)\) by the fixed field hypothesis. As \(j(c)\) is integral, `integerRange_intersection` gives \(c\in R\). The converse uses compatibility with \(F\). `image_descent` uses `fixedCoefficientDescent` first over the fields and then for the square of integer rings and fields. This gives descent of fixed points and reflection of the integral image. Injectivity of extension on scheme points gives uniqueness.

In `orbit_reduction`, the section \(x\) is fixed by coefficient change, and \(z\cdot x=x\), \(z\rho(g)=g\). Equivariance gives
\[
  \sigma(g^{-1}\cdot x)=\rho(g)^{-1}\cdot x=(z\rho(g))^{-1}\cdot x=g^{-1}\cdot x.
\]
Let \(y\) descend this point. By injectivity and equivariance, \(h\) fixes \(y\) precisely when \(g i(h) g^{-1}\) fixes \(x\), where \(i\) denotes extension of group points. The extension of \(h^{-1}\cdot y\) is \((g i(h))^{-1}\cdot x\). By reflection of integrality the two tests agree, so the sets defined by existence of coset representatives agree as well. `modelPointAction_compat` supplies the equivariances and the model test, and uniqueness of maps to the unit gives the fixed section condition.
