# Lower estimates for weak derivatives

Write \(j\) for the inclusion, \(D_i\) for the symmetric operators,
\(\Delta=\sum_i D_i^2\), and \(J\) for the auxiliary test. Suppose \(T\)
represents its squared norm, so \(\langle jTu,ju\rangle=\|Ju\|^2\).
`WeakData` consists of the identities
\[
\langle jD_i u,w\rangle=\langle ju,y_i\rangle,\qquad
\langle jTu,w\rangle=\langle Ju,F\rangle
\]
for every domain vector \(u\). The ambient vector \(w\) need not lie in
the image of \(j\).

For nonnegative \(a,t\), suppose \(A=j(a\Delta+tT)\) has dense range and
\[
c\|ju\|^2\le q(u)=a\sum_i\|jD_i u\|^2+t\|Ju\|^2.
\]
Then `WeakData.lower` gives \(c\|w\|^2\le B=a\sum_i\|y_i\|^2+t\|F\|^2\).

This is a direct duality argument. The energy identity gives
\(q(u)=\langle Au,ju\rangle\). The two weak identities and the bound of
twice an inner product by the sum of the squared norms give
\(2\langle Au,w\rangle\le q(u)+B\). For \(c>0\), apply the same elementary
inequality to \(Au,cju\) to get \(2c q(u)\le\|Au\|^2+c q(u)\). Combining
gives \(2c\langle x,w\rangle\le\|x\|^2+cB\) for \(x=Au\). Continuity
and density extend this to \(x=cw\), which proves the result.
Nonpositive \(c\) is immediate from the signs.
