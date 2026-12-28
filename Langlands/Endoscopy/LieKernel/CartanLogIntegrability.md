# Logarithmic discriminant weights on a Cartan

`Langlands.Endoscopy.LieKernel.cartanLogIntegrable` proves the Cartan
clause of `DiscriminantIntegrabilityStatement`. Let \(G\) be connected
reductive over a characteristic-zero nonarchimedean local field \(F\),
let \(\mathfrak g\) be its Lie algebra, and fix a regular \(y\).
On the Lie centralizer \(C=\mathfrak g_y\), the function
\[
 v\longmapsto
 \begin{cases}
 \max(1,-\log |D(v)|_F)^n & v\text{ regular},\\
 0 & \text{otherwise}
 \end{cases}
\]
is integrable on each compact set for every additive Haar measure
and every \(n\in\mathbb N\), including \(n=0\). Here \(D\) is
`lieDiscriminant` and the absolute value is residue-normalized.

## The discriminant on a fixed quotient

The argument adapts the homogeneous polynomial method of
`Langlands.HarmonicAnalysis.UnitConjugation.cartanDiscriminantNegativePower`
to the quotient definition of \(D\).
`CartanLogIntegrability.exists_polynomial` works in any finite-dimensional
Lie algebra with a subspace \(C\) preserved by \(\operatorname{ad}(v)\)
for each \(v\in C\). In linear coordinates \(e\) on \(C\), take the
constant coefficient \(P\) of the characteristic polynomial of the
linear family of endomorphisms induced on \(\mathfrak g/C\).
`LinearMap.polyCharpoly_coeff_isHomogeneous` gives homogeneity of degree
\(m=\dim(\mathfrak g/C)\). If \(\ker\operatorname{ad}(v)=C\), evaluation
and the determinant formula give \(D(v)=(-1)^m P(e(v))\).

For \(C=\mathfrak g_y\) the invariance follows from
`RegularLocal.cartan_le_comap`. Evaluation at \(y\) proves that \(P\)
is nonzero. By `RegularCartan.exists_bad`, outside finitely many
subspaces missing \(y\), each \(v\in C\) is regular with Lie
centralizer \(C\). `CartanLogIntegrability.ae_regular_cartan_eq` uses
`RegularNull.measure_submodule_eq_zero` to discard those subspaces.

## From a small negative power to all logarithmic powers

Choose continuous linear coordinates \(e\). By
`haarAbsoluteValueComparison` there is \(r>0\) with
\(|a|_F=\|a\|^r\). Thus \(\Delta(v)=\|P(e(v))\|^r\) is continuous and
equals \(|D(v)|_F\) almost everywhere. Push the given Haar measure
forward along \(e\) and apply `homogeneousPolynomialNegativePower`.
Pulling back from the image of the compact set gives integrability of
\(\Delta^{-\delta/r}\) there for some \(\delta>0\).

Compactness bounds \(\Delta\) from above and gives finite measure.
`integrableOn_logPower_of_negativePower` therefore yields integrability
of \((1+|\log\Delta|)^n\). Almost everywhere the prescribed weight
equals the measurable function \(\max(1,-\log\Delta)^n\), which is
nonnegative and bounded by this integrable function. This also handles
the specified value on the exceptional set.
