# Growth of the lifted split coordinate

For a finite central cover \(p\) and a minimal parabolic pair \(P\), write
a lifted group element in compact-first Iwasawa coordinates as \(k a_X n\).
The Levi projection applied to the ambient image of \(k^{-1}g\) and its
inverse recovers the images of \(a_X\) and \(a_X^{-1}\). The compact factors
have uniformly bounded ambient norms. Thus both images are bounded by a
fixed multiple of the algebraic scale of \(g\).

The common bound `splitExponentialHeight X` is the maximum of \(1\) and
the two ambient exponential norms. The positive involution realizes the
ambient algebra faithfully in real
matrices, where the image of \(X\) is self-adjoint. Each spectral value \(t\)
of that image satisfies bounds for \(e^t\) and \(e^{-t}\) by the norms of the
two matrix exponentials. Continuous functional calculus bounds the
self-adjoint norm by the logarithm of their common height bound. A bounded
linear left inverse of the faithful representation transfers this estimate
back to the ambient algebra.

The resulting bound `exists_exp_norm_coverSplitCoordinate_le` controls the
exponential of a fixed positive multiple of \(\|X\|\) by a constant times
the algebraic scale of \(g\). This is a derived logarithmic Iwasawa-coordinate
estimate for the exponential factors in the opposite-chart argument of
Bernstein–Krötz, *Smooth Fréchet Globalizations of Harish-Chandra Modules*,
arXiv:0812.1684v3, Theorem 12.2, pp. 57–58.
