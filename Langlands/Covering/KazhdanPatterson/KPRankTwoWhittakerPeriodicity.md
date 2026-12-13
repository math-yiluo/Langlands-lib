# Left transformation of the rank-two Whittaker coefficient

The module `KPRankTwoWhittakerPeriodicity` proves that the Whittaker coefficient
`borelWhittakerCoefficient` of a function on a group lying over \(\mathrm{GL}_2(\mathbb A_K)\)
transforms under the lifted upper unipotent matrices by the additive character \(\psi\), and
derives the invariance used in the equivariance part of Kazhdan–Patterson Theorem II.3.1 b)
(*Metaplectic forms*, pp. 130–131).

## Block averages

`blockWhittakerAverage u ψ φ e` is the integral over the matrices \(X\) over \(\mathbb A_K/K\) of
shape \((a,b)\), for the Haar probability measure `matrixQuotientHaar`, of
\(\overline{\psi}(\tilde X_{a-1,0})\,\varphi(u(\tilde X)e)\), where \(\tilde X\) is the chosen
lift `matrixLift X`. Suppose that \(u\) agrees with the lift \(s\) of the rational points on
rational matrices, that \(\varphi\) is left invariant under \(s\), and that \(\psi\) is trivial
on \(K\). Then `blockWhittakerAverage_lift_mul` states
\[
\mathrm{av}_\psi\varphi(u(Y)e)=\psi(Y_{a-1,0})\,\mathrm{av}_\psi\varphi(e)
\]
for every adelic block matrix \(Y\). The proof writes \(\tilde X+Y\) as the lift of
\(X+\bar Y\) plus a rational matrix \(C\) (`exists_rational_of_matrixQuotientMap_eq`). The
rational part is absorbed by the left invariance of \(\varphi\) (`constantTermIntegrand_mk`)
and by \(\psi(C_{a-1,0})=1\). The integrand at \(u(Y)e\) is therefore \(\psi(Y_{a-1,0})\) times
the integrand at \(e\) evaluated at \(X+\bar Y\). The translation invariance of the Haar measure
(`integral_add_right_eq_self`) then gives the formula. No continuity of \(\varphi\) is needed.
The helper `matrixQuotientMap_add` records that reduction modulo \(K\) is additive.

## Rank two

For \(r=2\) the Whittaker coefficient is the average along the radical of shape \((2,0)\),
which is the identity (`blockWhittakerAverage_zero`), followed by the average along the radical
of shape \((1,1)\). Hence `borelWhittakerCoefficient_rankTwo_lift_mul`:
\[
W_\psi\varphi\bigl(U_{1,1}(y)\,e\bigr)=\psi(y)\,W_\psi\varphi(e),
\]
where \(U_{1,1}\) is the lift of the upper unipotent radical in the family `U`.

If \(h\,n\,h^{-1}=U_{1,1}(y)\) with \(\psi(y)=1\), then \(hn=U_{1,1}(y)\,h\). So
`borelWhittakerCoefficient_rankTwo_mul_eq_of_conj` gives \(W_\psi\varphi(hn)=W_\psi\varphi(h)\).
Since the coefficient commutes with right translation (`borelWhittakerCoefficient_mul_right`),
`borelWhittakerCoefficient_rankTwo_rightTranslate_eq` states the same equality for the right
translate \(x\mapsto\varphi(xn)\) evaluated at \(h\). In the proof of Theorem II.3.1 b), these
identities make the Whittaker coefficient at \(h\) vanish on the differences
\(R(n)\varphi-\varphi\) as soon as \(h\) conjugates \(n\) into the kernel of \(\psi\).

## Conjugation by diagonal elements

`blockUnipotent_one_one_val` identifies the \((1,1)\) block unipotent matrix with
\(\begin{pmatrix}1&y\\0&1\end{pmatrix}\). For a diagonal \(P\in\mathrm{GL}_2(R)\) over a
commutative ring, `diagonal_mul_inv_diagonal_entries` gives
\(P_{00}(P^{-1})_{00}=P_{11}(P^{-1})_{11}=1\). `conj_blockUnipotent_one_one_of_diagonal` then
states \(P\begin{pmatrix}1&y\\0&1\end{pmatrix}P^{-1}=
\begin{pmatrix}1&P_{00}\,y\,(P^{-1})_{11}\\0&1\end{pmatrix}\); its proof first shows that
\(P^{-1}\) is diagonal.

In the cover, `conj_unipotentLift_of_diagonal` lifts this identity. Let
\(p:E\to\mathrm{GL}_2(\mathbb A_K)\) have central kernel killed by a positive integer, and let
\(h\in E\) have diagonal projection \(P\). Then
\(h\,U_{1,1}(y)\,h^{-1}=U_{1,1}\bigl(P_{00}\,y\,(P^{-1})_{11}\bigr)\). The homomorphism
\(y\mapsto h\,U_{1,1}\bigl((P^{-1})_{00}\,y\,P_{11}\bigr)\,h^{-1}\) lifts the unipotent radical,
so it equals \(U_{1,1}\) by `IsUnipotentLift.unique`. Evaluating at \(P_{00}\,y\,(P^{-1})_{11}\)
gives the formula.

`borelWhittakerCoefficient_rankTwo_rightTranslate_lift_eq` combines the two:
under the same hypotheses, with \(\varphi\) left invariant under \(s\) and \(\psi\) trivial on
\(K\), if \(\psi\bigl(P_{00}\,y\,(P^{-1})_{11}\bigr)=1\) for the upper entry \(y\) of \(Y\), then
the Whittaker coefficient of \(x\mapsto\varphi(x\,U_{1,1}(Y))\) at \(h\) equals that of
\(\varphi\) at \(h\).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
Theorem II.3.1, printed pp. 130–131 (PDF pp. 97–98); the Whittaker coefficients of §II.2.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
