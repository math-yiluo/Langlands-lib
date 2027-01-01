# Proof of the nonarchimedean trace estimates

`Langlands.Stabilization.Local.PadicTraceBound.padicTraceBound` proves
`Langlands.Stabilization.Local.PadicTraceBound.Statement`. The two
calculations correspond to Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.7.3, pp. 1232–1233 (PDF pp. 671–672),
(6) and (8), `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## The compact constant term

Choose a Schwartz–Bruhat representative of the constant term by
surjectivity of the quotient map. The kernel of the linear height is
open by local constancy. Apply `Hecke.TestFunction.commonCompactOpenBiInvariance`
to the singleton consisting of the representative \(\phi\) and this open
kernel. This gives a compact open subgroup \(K\) of the kernel fixing
\(\phi\) on both sides. The additive law for the height shows that \(K\)
also fixes every phase multiple \(\psi_s(m)=e^{i s(H(m))}\phi(m)\).
`Spectral.imaginaryTrace_eq_heightMultiply` moves the twist onto the
test. This keeps its pointwise absolute value unchanged.

By left invariance, `Hecke.integratedAction_mem_fixedVectors` places
the image of \(\rho(\psi_s)\circ A\) in \(W=\pi^K\). Admissibility gives
finite dimension, so `FiniteRankEnd.trace_eq_subspace` computes the trace
on \(W\). For an orthonormal basis vector \(v\) of \(W\),
`Hecke.integratedAction_dual` gives the diagonal entry
\[
  \int_{M(F)} \psi_s(m)\langle v,\rho(m)A v\rangle\,dm .
\]
Both \(\rho(m)\) and the operator \(A\) at the origin preserve norms.
By Cauchy–Schwarz the coefficient has modulus at most one. Summing the
integral bounds gives
\[
  |\pi.\mathrm{compact}(\phi,s)|
    \le \dim(\pi^K)\int_{M(F)}|\phi(m)|\,dm .
\]
The same \(\phi\) and \(K\) work for every \(\pi\) and \(s\). A uniform
bound on the dimensions supplies the representation-independent
constant used in (6).

## The epsilon class

Write \(q=\epsilon_{\tilde M}^{\tilde G}(f)\) and let \(a_\pi(X)\) be
`Schwartz.classCoefficient` of \(q\) for \(\pi\)'s descended trace.
Each phase has modulus one. By the summability hypothesis,
`norm_tsum_le_tsum_norm` gives
\[
  |\pi.\mathrm{almost}(q,s)|
  =\left|\sum_X e^{i s(X)}a_\pi(X)\right|
  \le \sum_X |a_\pi(X)|.
\]
The sequences \(X\mapsto |a_\pi(X)|\) form a finite set by hypothesis,
so their sums do too. For any upper bound \(c\) of those sums, \(\max(0,c)\)
works for every representation in the family and every imaginary
parameter, including the case of an empty family.

For (8) MW use finiteness of the contributing representations and
continuity on a compact torus. Here finiteness concerns the absolute
coefficient sequences, and the series estimate gives uniformity
directly. Establishing finiteness and summability for a particular
family is separate from this estimate.
