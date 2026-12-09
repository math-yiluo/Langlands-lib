# Negative-trace contraction on the signature-skew algebra

The continuous linear map `unitaryLieTraceContraction` contracts a
complex-valued real bilinear form with the inverse negative real trace
pairing on the signature-skew subspace. Evaluating it on the second
Fréchet derivative gives `unitaryLieTraceLaplacian`.

For \(B(X,Y)=-\sum_i\operatorname{Re}\operatorname{tr}(X_iY_i)\),
pairing a signature-skew matrix with the imaginary diagonal direction at
\((i,a)\) extracts \(\operatorname{Im} X_{i,aa}\). For \(a<b\),
pairing with the real or imaginary direction at \((i,a,b)\) extracts the
corresponding part of \(X_{i,ab}\) multiplied by twice the product of
the signature signs at \(a,b\). The reverse entry is determined by the
signature-skew equation. Thus the directions \(e_j\) with weights \(w_j\)
equal to \(1\) on the diagonal and half the signature product on each
root-plane direction give the reconstruction
\(X=\sum_j w_j B(X,e_j)e_j\).

Let \(L\) be conjugation by a unitary matrix tuple and \(H\) the bilinear
form to contract. Expand the first argument of each \(H(Le_j,Le_j)\)
by reconstruction and exchange the two sums. Trace invariance and
symmetry give \(B(Le_j,e_k)=B(L^{-1}e_k,e_j)\). The resulting inner
sum in the second argument is
\(\sum_j w_j B(L^{-1}e_k,e_j)Le_j=e_k\), by reconstruction of
\(L^{-1}e_k\). This proves the covariance used in radial
differentiation.
[Harish-Chandra, *Fourier Transforms on a Semisimple Lie Algebra I*, Theorem 3, p. 225](https://doi.org/10.2307/2372680)
