# Uniform truncation of quadratic Gauss integrals

This module derives the truncation estimate used to evaluate the quadratic
terms in stationary phase. Write \(\alpha\) for the residue-normalized
absolute value on the characteristic-zero nonarchimedean local field \(F\).
For a nondegenerate symmetric bilinear form \(q\) on a finite-dimensional
\(F\)-space \(V\), put \(f_a(v)=\psi(aq(v,v)/2)\). Its polarization is
\((v,w)\mapsto\psi(aq(v,w))\), so for \(a\ne0\) this is a nondegenerate
second-degree character.

Let \(N\) be continuous with \(N(tv)=\alpha(t)N(v)\).
`StationaryGauss.integral_subgroup` gives a constant \(C>0\) such that for
\(a\ne0,\ r>0,\ \alpha(a)r^2\ge C\), every compact open additive subgroup
containing \(\{v:N(v)\le r\}\) has integral of \(f_a\) equal to its Weil
index, using the measure self-dual for its polarization.

Choose a compact annulus \(K\) away from zero meeting every square class.
Indeed, for an auxiliary compatible field norm and \(\|b\|>1\), multiplying
by a suitable integral power of \(b^2\) places the norm in
\([1,\|b\|^2]\). Joint local constancy of \(f_c(v)\) and the tube lemma at
\(K\times\{0\}\) give a compact open additive subgroup \(M\) on which all
the \(f_c\) for \(c\in K\) are trivial.

Write \(c=at^2\in K\). Then \(f_a\) is trivial on \(tM\). If \(w\)
annihilates \(tM\) under the polarization of \(f_a\), then \(atw\)
annihilates \(M\) under that of \(f_1\). By compactness of this last
annihilator there is a fixed bound
\[
  \alpha(c)\alpha(a)N(w)^2=N(atw)^2\le B.
\]
Take \(C=\max(B,1)/d\), with \(d>0\) a lower bound for \(\alpha\) on \(K\).
The size hypothesis implies \(N(w)\le r\). Thus the integration subgroup
contains the required annihilator in `Theta.setIntegral_eq_weilIndex`.
The Fourier constant for the chosen measure is one.

`ball_subgroup` treats nonnegative \(N\) vanishing only at zero and
satisfying the strong triangle inequality. Its closed balls of positive
radius are subgroups containing open neighborhoods of zero. For compactness
use the compact shell of `StationaryGeometry` in \(F\times V\), away from
the origin and meeting each line through \((1,w)\) and zero. The closed part cut out
by \(N(v)\le\alpha(s)r\) has \(s\ne0\), so its continuous image under
\((s,v)\mapsto s^{-1}v\) is compact. Scaling \((1,w)\) into the shell
for each \(w\) in the ball exhibits the ball as a closed subset of this image.
