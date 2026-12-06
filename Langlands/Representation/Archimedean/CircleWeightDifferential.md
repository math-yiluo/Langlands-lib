# The differential of a circle representation and its weights

`HasCircleDifferential` says that along \(t\mapsto e^{it}\), the
derivative at zero of every scalar orbit coefficient is given by
\(iA\). Translation by a circle element gives the derivative at
every \(t\). If \(Av=av\), the scalar orbit satisfies the equation
\(f'=iaf\), so the circle acts on \(v\) along this path by \(e^{iat}\).
The period \(2\pi\) forces \(a\) to be an integer for a nonzero
eigenvector.

Conversely, differentiating the character \(z\mapsto z^m\) at the
identity gives \(im\). Linear functionals separate vectors, and the
circle exponential is onto. Hence the weight \(m\) space equals the
eigenspace of \(A\) at \(m\).

This is the elementary passage between a diagonal circle character
and its Lie algebra weight. The proof uses the scalar exponential
solution in `Langlands.Automorphic.CuspidalAdmissible.CentralEigen`
and does not require a topology on the representation space.
