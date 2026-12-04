# Exchanging opposite canonical root lifts

**Setting.** \(q\colon W\to\mathrm{SL}_{m+1}(F)\) is a surjective homomorphism whose kernel is
central and killed by a natural number \(e\) with \(e\neq0\) in \(F\). Fix a root \((i,j)\). Let
\(x(a)\) and \(y(a)\) be the Library's canonical lifts `transvectionPowerLift` of the root
elements \(1+aE_{ij}\) and \(1+aE_{ji}\), let \(w(s)=x(s)\,y(-s^{-1})\,x(s)\) be the Weyl lift
`rootWeylPowerLift`, \(h(A)\) the coroot lift `rootCorootPowerLift` and
\(d(A,B)=h(A)h(B)h(AB)^{-1}\) its defect `rootCorootPowerDefect`, a central element.

- `transvectionPowerLift_mul` and `transvectionPowerLift_zero` (the latter in `KPRankOneBruhat`): \(x(a)x(b)=x(a+b)\) and
  \(x(0)=1\), because the canonical lifts of one root group form the homomorphism
  `transvectionPowerHom`.
- `rootCorootPowerLift_conj` in `KPRankOneBruhat`: \(h(A)\,x(a)\,h(A)^{-1}=x(A^2a)\). The element \(h(A)\) projects to
  the diagonal matrix with entries \(A\) at \(i\) and \(A^{-1}\) at \(j\), and the Library lemma
  `conj_transvectionPowerLift` transports the conjugation of root elements to the lifts.
- `transvectionPowerLift_swap`: if \(c\) and \(A=1+cv\) are units, then
  \[
  x(v)\,y(c)=y(c/A)\cdot d(A,c^{-1})^{-1}\,h(A)\cdot x(v/A).
  \]
  This lifts the matrix identity
  \(\begin{psmallmatrix}1&v\\0&1\end{psmallmatrix}\begin{psmallmatrix}1&0\\c&1\end{psmallmatrix}
  =\begin{psmallmatrix}1&0\\c/A&1\end{psmallmatrix}\begin{psmallmatrix}A&0\\0&A^{-1}\end{psmallmatrix}
  \begin{psmallmatrix}1&v/A\\0&1\end{psmallmatrix}\) in the coordinates \(i,j\). The proof uses
  only additivity of \(x\) and \(y\), the definition of \(w\), and the definition
  \(h(B)=w(B)\,w(1)^{-1}\) of the coroot lift. It writes
  \(y(c)=x(c^{-1})\,w(-c^{-1})\,x(c^{-1})\) and, for \(s=Ac^{-1}=v+c^{-1}\),
  \(x(s)=y(s^{-1})\,x(-s)\,w(s)\). The product \(w(Ac^{-1})\,w(-c^{-1})\) equals
  \(d(A,c^{-1})^{-1}h(A)\) (with the Library lemma `rootWeylPowerLift_neg`), and moving
  \(x(-s)\) past \(h(A)\) by `rootCorootPowerLift_conj` collects the remaining root lifts into
  \(x(v/A)\).

The module `LiftedIwahori` uses the exchange with \(c\) in an ideal and \(v\) integral to move
lower root lifts past upper ones; there the defect vanishes by hypothesis.
