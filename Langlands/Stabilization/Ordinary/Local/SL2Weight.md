# The split regular integrand for \(SL_2\)

`Langlands.Stabilization.Ordinary.Local.SL2WeightStatement` computes
the matrix argument, discriminant factor and weight in the defining
integrand of \(J_T(\gamma,f)\) for the diagonal torus \(T\). The
source is Arthur, *On the transfer of distributions: weighted orbital
integrals* (1999), Introduction, p. 2 of the 106-page author version,
first display. This is a rank-one calculation from that definition.
The volume convention is `Langlands.Endoscopy.Weighted.arthurWeight`.

Use the character \(\operatorname{diag}(a,a^{-1})\mapsto a\) as
coordinate on the split torus, natural logarithms for the heights and
Lebesgue measure on the relative real line. Over a nonarchimedean
local field of characteristic zero take the residue-normalized absolute
value \(v\), the maximum row norm \(r\), and the integral matrices
in \(SL_2\) as \(K\). Over \(\mathbb R\) take the usual absolute
value, Euclidean row norm and \(K=SO(2)\). Denote the rows of \(g\)
by \(g_0,g_1\).

`SL2WeightFormula` uses
\[
 H_{\rm up}(g)=-\log r(g_1),\qquad
 H_{\rm low}(g)=\log r(g_0).
\]
Both functions are right \(K\)-invariant, and each on the corresponding
triangular subgroup equals the logarithm of the absolute value of the
first diagonal entry. These are the Iwasawa height identities.

For \(\gamma=\operatorname{diag}(a,a^{-1})\) with \(a\ne a^{-1}\),
the roots take values \(a^2,a^{-2}\). The asserted discriminant
calculation is
\[
  \sqrt{v((1-a^2)(1-a^{-2}))}=v(a-a^{-1}).
\]
Put \(n(x)=\left(\begin{smallmatrix}1&x\\0&1\end{smallmatrix}\right)\).
At \(g=n(x)k\) with \(k\in K\),
\[
 g^{-1}\gamma g=k^{-1}
 \begin{pmatrix}a&(a-a^{-1})x\\0&a^{-1}\end{pmatrix}k.
\]
The volume of the convex hull of the two negative heights is
\(\log\max(1,v(x))\) at a finite place and
\(\frac12\log(1+x^2)\) over \(\mathbb R\).

The formulas determine the factors in the ordinary weighted orbital
integrand in these coordinates. They do not include a quotient
integration formula, the spectral correction defining \(I_T\), or the
endoscopic comparison.
