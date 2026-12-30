# One discriminant exponent for all operators

In `Langlands.Stabilization.Local.Archimedean`, `uniformExponent` proves
[`UniformExponentStatement`](UniformExponent.md). The key is that the
estimate for each generator holds for **every** test function. This permits
a change of test function depending on the operator after the exponent has
already been fixed.

## Choosing the exponent

Write \(S=u\cap\mathrm{reg}\), \(D(X)=\prod_{\alpha\in R}\|\alpha(X)\|\)
and \(A_U=\mathrm{act}(U)\). For each generator \(U_i\), hypothesis (5)
gives \(N_i\in\mathbb N\) such that for each test function \(h\),
\(\|A_{U_i}(\varphi(h))(X)\|D(X)^{N_i}\) is bounded on \(S\). Take
\[
 N=\sup_{i\in\mathrm{Fin}\,k}N_i
\]
using `Finset.univ.sup`, which gives zero for the empty family.

## Expanding an arbitrary operator

Now fix \(U\) and \(f\). By finite generation choose \(z_i\) with
\(U=\sum_i U_i\,\mathrm{hc}(z_i)\). Write \(z_i f\) for `zact (zs i) f`.
Additivity in the operator and the product law give, for \(X\in S\),
\[
 A_U(\varphi(f))(X)
 =\sum_i A_{U_i}\bigl(A_{\mathrm{hc}(z_i)}(\varphi(f))\bigr)(X)
 =\sum_i A_{U_i}(\varphi(z_i f))(X).
\]
For the last equality, (6) identifies the inner functions on all of \(S\).
Locality of \(A_{U_i}\) allows their replacement inside the outer operator
at each \(X\in S\). Denote the resulting summands by \(g_i(X)\).

## Bounding the sum

Apply the generator estimate with \(h=z_i f\). Since \(N_i\le N\) by
`Finset.le_sup`, [`IsBoundedWithExponent.mono`](DiscriminantBoundProof.md)
with the same root set on both sides gives constants \(c_i\) such that
\(\|g_i(X)\|D(X)^N\le c_i\) on \(S\). Here boundedness of \(u\) and finite
dimensionality bound the extra factor \(D(X)^{N-N_i}\). The comparison
requires no division by \(D(X)\).

By `rootDiscriminant_nonneg`, the power multiplying the triangle inequality
is nonnegative. Thus on \(S\),
\[
 \|A_U(\varphi(f))(X)\|D(X)^N
 \le \sum_i \|g_i(X)\|D(X)^N
 \le \sum_i c_i.
\]
This constant can depend on \(U\) and \(f\), while \(N\) works for both
variables simultaneously.

## Source and scope

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.8.2, printed pp. 1114–1115 (PDF pp. 554–555,
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The proof assumes (5), (6) and the finite expansion over the image of the
Harish-Chandra homomorphism. It establishes the uniform exponent used just
before the application of Lemma IX.8.1 on p. 1115.
