# The Weil-normalized ordinary Lie coefficient

`Langlands.Endoscopy.Tempered.WhittakerWeilCoefficientStatement`
calculates the quasi-split coefficient underlying AGIKMS,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.3,
Lemma D.3.1 and its proof, pp. 185–188. Appendix D.3, pp. 183–184, uses
pullback of test functions along the exponential map. Appendix D.4,
p. 189, applies the comparison to regular coefficients. The pointwise
exponential identity below is a separate hypothesis.

Let \(F\) be a characteristic zero nonarchimedean local field, \(K\) an
ultrametric normed algebraic closure with continuous structure map.
Use an ordinary context on \(S,S,H\) with connected reductive \(S,H\),
group factor data, and kernels \(U,V\) for \(S,H\) with the same
additive character \(\psi\). Require `Compatible U U V`. Let \(B\) be
the extension of the form of \(U\) to the geometric Lie algebra and
\(\pi\) the Lie map from the simply connected cover to \(S\). Assume a
rational vector on the cover whose geometric image \(Y\) lies in the
sum of the negative simple root spaces and satisfies
\(B(\pi X_j,\pi Y)=1\) for every pinned simple root vector.

There exists a rational splitting of the cover with simple vectors
\(\tfrac12 B(\pi H_j,\pi H_j)X_j\), where \(H_j\) is the simple coroot
vector. Consider any ordinary diagram for \(y,x\) with this splitting
and a Lie choice \(c\). Assume the following.

* The diagram has \(z=x\), and with its original splitting has
  `AuxiliaryOn` group data.
* There are given finite root data for the common torus in \(S,H\),
  realized by the two inclusions after base change. The endoscopic one
  is a root subpairing, and \(s_T\) from \(c\) is trivial on a coroot
  exactly when the corresponding root is endoscopic.

There are rational complements of the two toral Lie algebras, with
`RationalRootSpace` presentations and canonical forms \(Q,Q'\).
Write \(\gamma_Q,\gamma_{Q'}\) for their Weil indices with \(\psi\).
Take any unit-valued functions \(\varepsilon_S,\varepsilon_T,\varepsilon_{T'}\)
of the additive character and put
\(\varepsilon=\varepsilon_T(\psi)/\varepsilon_{T'}(\psi)\).
Assume a group transfer factor with the original Whittaker normalization
and this scalar. Suppose \(E\) is square homogeneous and on all its
matching rows near zero satisfies the exponential identity
\[
  \Delta(\exp v,\exp u)d_H(v)=E.\Delta(v,u)d_S(u)
\]
for every pair of exponentials, using square roots of absolute Lie
discriminants. If \(y\) is a row of \(E\) and \(x\) is in its image, then
\[
 k=\frac{U.\gamma}{V.\gamma}E.\Delta(y,x),\qquad
 \frac{k}{I(c)}=\frac{\gamma_Q}{\gamma_{Q'}}\varepsilon .
\]
In particular, **assuming** the Kottwitz identities
\(\gamma_Q=\varepsilon_S(\psi)/\varepsilon_T(\psi)\) and
\(\gamma_{Q'}=\varepsilon_S(\psi)/\varepsilon_{T'}(\psi)\),
one has \(k=I(c)\). Thus \(I(c)=1\) implies \(k=1\).
The identification of the epsilon functions, the two Kottwitz
identities, and the triviality of the scaled first factor at a
Kostant value are separate inputs.
