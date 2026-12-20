# Opposite factors and the pinned Whittaker character

Work over a nonarchimedean local field \(F\) of characteristic zero.
Take the split symplectic or split odd special orthogonal matrix group
of rank \(n\), its standard maximal unipotent \(U\) and its lower
triangular subgroup \(P\) (`oppositeBorel`). Let \(\psi\) be a unitary
additive character and \(\chi\) the pinned character of \(U\) defined
using \(\psi\). Suppose \(e\) is a chart on the Lie algebra containing
zero in its source and given by the matrix exponential there.

`SplitDirectionsStatement` asserts that both subgroups are closed and
\(\chi\) is locally constant. It provides a Lie algebra element \(X\)
which is a sum of the negative simple vectors with nonzero coefficients
and is torus conjugate over \(F\) to their unweighted sum. It also gives
a homomorphism \(a:F^\times\to G\) into the diagonal torus. Its
conjugation multiplies entry \((i,j)\) by \(t^{2i}/t^{2j}\)
(`PrincipalAction`).

For every \(M\) in one neighborhood of zero and every \(t\in F^\times\),
put \(z=a(t)e(M)a(t)^{-1}\) and
\(\alpha_t(M)=\psi(-t^{-2}\operatorname{tr}(XM))\) viewed in
\(\mathbb C^\times\). Then

* \(z\in U\) exactly when \(M\) is strictly upper triangular.
  In this case \(\chi(z)^{-1}=\alpha_t(M)\).
* \(z\in P\) exactly when \(M\) is lower triangular.
  In this case \(\alpha_t(M)=1\).

These identities connect the opposite orbit and pinned character in
AGIKMS, Appendix D.3 and D.5, to the exponential factors of the compact
subgroups in Varma, Lemmas 5–6. They fix the Fourier sign for the inverse
character used in the regular coefficient calculation.
