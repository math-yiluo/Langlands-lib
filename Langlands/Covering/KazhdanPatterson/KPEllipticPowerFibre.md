# Power fibres and the elliptic character formula

These lemmas give the algebra and density argument behind the full-group case of
J. Zou, *Local metaplectic correspondence and applications*, §3.1, equation (3.2)
on p. 9 and Remark 3.3 on p. 10 (`zou-2023-local-metaplectic-correspondence`,
SHA-256 `5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`).
The proofs using the centralizer algebra and scalar shifts are internal derivations.

## The fibre of an elliptic power

Let \(n>0\) and suppose that \(F\) contains a primitive \(n\)-th root of unity.
If \(A=x^n\) is regular elliptic, `kp_elliptic_pow_eq_iff` identifies every solution
of \(t^n=A\) in \(\mathrm{GL}_r(F)\) with a scalar translate \(\zeta I_r x\),
where \(\zeta\in\mu_n(F)\). Indeed, both \(t\) and \(x\) commute with \(A\).
By `regularMatrixCentralizerAlgebra` they come from the field obtained by adjoining
a root of the characteristic polynomial of \(A\). Their quotient in this field has
\(n\)-th power one, hence is a power of the given primitive root. The converse follows
by commutativity with scalars. For \(r>0\) the scalar embedding is injective, so
summing a constant over this fibre gives \(n\) times its value.

## Density by scalar shifts

Let \(F\) be a nonarchimedean local field of characteristic zero and \(x\) regular
elliptic. Write \(a\) for the root of its characteristic polynomial in the field
obtained by adjoining that root. For any two distinct embeddings \(\sigma,\tau\)
into an algebraic closure, the polynomial
\[
  (\sigma(a)+X)^n-(\tau(a)+X)^n
\]
is nonzero by evaluation at \(-\tau(a)\). Outside a finite set of \(c\in F\), the
images of \((a+c)^n\) under all \(r\) embeddings are therefore distinct. Its minimal
polynomial has degree at least \(r\) and divides the characteristic polynomial of
\((x+cI_r)^n\) by injectivity of evaluation and Cayley–Hamilton. The two monic
polynomials coincide, giving irreducibility and hence separability in characteristic
zero. The open embedding of the general linear group into matrices and continuity of
scalar shifts allow \(x+cI_r\) to be chosen in any given open neighbourhood of
\(x\), since the punctured neighbourhood filter at zero avoids any finite set.
This proves `exists_kp_elliptic_pow_mem`.

## Simplifying the character sum

`IsKPCharacterLift.elliptic_of_star` assumes that \(x^n\) is regular elliptic and
that the star map agrees at all scalar translates in its fibre. Each lift ratio in
(3.2) is then one. Triviality of the scalar character on \(\mu_n(F)\) and scalar
invariance of the Weyl discriminant make the other factors constant too. Uniqueness
of local character values permits any witnesses \(a=\theta_{\tilde\pi}(x^*)\)
and \(b=\theta_\pi(x)\). Thus, with \(C=\texttt{kpCharacterLiftConstant}\) and
\(\Delta=\texttt{kpWeylDiscriminantFactor}\), the formula becomes
\[
  \Delta(x^n)a=C^{-1}n\Delta(x)b.
\]
`kpCharacterLiftConstant_pos` proves positivity of \(C\) in characteristic zero
from positivity of the central degree and the normalized absolute values of the
positive integer factors.
