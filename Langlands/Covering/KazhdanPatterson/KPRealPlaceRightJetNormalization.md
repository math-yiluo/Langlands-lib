# Real-place normalization with a varying right argument

Fix compact supports \(K_\theta \subset \mathbb R\) and \(K_x \subset X\),
where \(X\) is a real normed space, and jet orders \(q_\theta>1\) and
\(q_x\geq 0\). `KPRealPlaceRightJetNormalizationStatement` gives a bounded
operator \(B(u)\) from order-\(q_\theta\) angular test jets supported in
\(K_\theta\) with values in order-\(q_x\) test jets supported in \(K_x\)
to the right-variable jet space of order \(q_x\) supported in \(K_x\).
The family is holomorphic in operator norm for \(\operatorname{Re}u>-1\).

The setup uses a real place of a number field containing a primitive
\(n\)-th root of unity, a covering projection, a coefficient group killed
by \(n\), and adjacent indices \(j=i+1\). The Hecke character \(\chi\)
is the root-power character of the inducing character \(\omega\) for
these indices. Write \(z\) and \(p\) for the real local exponent and sign
parity of \(\chi\), and set \(u(\nu)=z/n+\nu_i-\nu_j\).

Let \(F\) satisfy the \(\nu\)-twisted Borel induced law for \(\omega\).
The statement supplies a continuous lift \(k\) of the real block rotation.
If the input jet \(J\) evaluates to \(\eta(x)F(k(\theta)g(x))\) for all
\((\theta,x)\in[0,\pi]\times X\), then for \(\operatorname{Re}u(\nu)>0\)
the output at \(x\) is
\[
  \bigl(B(u(\nu))J\bigr)(x)
  =\Gamma_{\mathbb R}\bigl(nu(\nu)+p\bigr)^{-1}
     \int_{\mathbb R}\eta(x)F\bigl(k(\pi/2)\widetilde u_{ij,v}(t)g(x)\bigr)\,dt .
\]
Here \(\widetilde u_{ij,v}\) is the lifted simple upper root at the real
place, and \(dt\) is Lebesgue measure. The jet hypothesis gives absolute
integrability of the cutoff-weighted integrand. At a point with
\(\eta(x)\ne0\), the unweighted integral converges absolutely and the
cutoff may be factored out. In Lean the outside-cutoff formula uses
Mathlib's total Bochner integral, which extends the integral by zero on
nonintegrable functions.

The local normalizing factor comes from Kazhdan and Patterson,
*Metaplectic forms*, Proposition I.6.1, p. 102. The proof uses
`kpAdelicRealAngleChart` and the positive-coroot covariance in
`kpRealAngleCovariance` to write the group integrand as a cotangent Mellin
weight times a compact angle evaluation. The same covariance theorem gives
opposite endpoint values for an odd root character. At a fixed right point,
the scalar Banach angle normalization supplies a continuation. The point
evaluation normalization theorem assembles these scalar continuations into
one operator in the nested jet norm.
