# Split translates in the lifted opposite chart

Let \(p\) be a finite central cover of a real reductive group, \(P\) a
minimal parabolic pair, and \(H\) its chosen regular split element. Write
\(\kappa(g)\) and \(X(g)\) for the compact and logarithmic split coordinates
of \(g\) in the lifted compact-first Iwasawa decomposition for \(P\).
Let \(n(Y)\) be the lifted opposite exponential and
\(c(Y)=\kappa(n(Y))\) its compact factor.
Write \(a_s=\widetilde a_{sH}\) and \(D_sY=\operatorname{Ad}(a_s)Y\).
Split conjugation gives \(a_s^{-1}n(D_sY)=n(Y)a_s^{-1}\).
Taking the compact and logarithmic split coordinates of both sides gives
\[
\kappa(a_s^{-1}c(D_sY))=c(Y),\qquad
X(a_s^{-1}c(D_sY))=X(n(Y))-sH-X(n(D_sY)).
\]

`normalizedSplitParameter` is the inducing parameter plus the half sum of
the positive roots with multiplicities. The module derives the value of a
normalized induced section at any group element from its compact restriction
and its transformation law. Applying
this to \(a_s^{-1}c(D_sY)\) gives the scalar
\(\exp((\nu+\rho)(sH+X(n(D_sY))-X(n(Y))))\) multiplying the compact value at
\(c(Y)\). This is the lifted coordinate calculation for the split
translation used in the Dirac sequence argument of
Bernstein–Krötz, [*Smooth Fréchet Globalizations of Harish-Chandra
Modules*](https://arxiv.org/abs/0812.1684), §12.1.4.
