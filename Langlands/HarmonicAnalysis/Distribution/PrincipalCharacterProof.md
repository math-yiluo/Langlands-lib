# Principal descent with a character and orbit support

The proof of `principalCharacter` constructs one test map for all orbits. Write
\[
 p.b=(g\,j(b),\beta(b^{-1})y),\qquad p=(g,y).
\]
The fibers of \(\pi\) are exactly these orbits. Apply `exists_principalProductAveraging` to the open surjection onto the clopen range. Extend its output by zero to get \(P\), and lift restricted tests by a linear right inverse to obtain \(\ell\). Thus
\[
 Pa(\pi p)=\int_B a(p.b)\,db,\qquad P\ell f(\pi p)=f(\pi p).
\]
The second map used in the construction is
\[
 Ra(y)=\int_G\omega(g)^{-1}a(g,y)\,dg .
\]
Finally `project` constructs \(A\) by averaging pullbacks on \(Y\) over representatives \(b\) of the finite set \(B/N\), with weight \(\omega(j(b))^{-1}\). The required map is \(A R\ell\).

## From the slice to the ambient space

For an \(N\)-covariant distribution \(S\) on \(Y\), each weighted summand evaluated by \(S\) is independent of the representative. Reindexing by left translation on \(B/N\) proves that \(U=S\circ A\) is \(B\)-covariant. Averaging preserves support on \(B y\) and fixes an already \(B\)-covariant distribution. The weighted integral \(R\) transforms by \(\omega(k)\) under pullback by left multiplication by \(k\) on \(G\). Under pullback by the right action of \(b\), it transforms by \(\omega(j(b))\) times pullback by \(\beta(b^{-1})\). Thus \(D=U\circ R\) is right invariant and supported on \(G\times B y\).

The key lemma `kills` proves that \(D(a)=0\) whenever \(Pa\) vanishes on the corresponding orbit. Lift the characteristic function of \(\pi(\operatorname{supp}a)\) by \(\ell\) to a test \(t\). This image is compact open. The function \(a(p)t(p.b)\) is a compactly supported test in the two variables since \(j\) is a closed embedding and both group coordinates lie in fixed compact sets on the support. Test Fubini, right invariance of \(D\), and inversion invariance of \(db\) give
\[
 D(a)=D\bigl(a\,((Pt)\circ\pi)\bigr)=D\bigl(t\,((Pa)\circ\pi)\bigr)=0 ,
\]
where in each product only the averaged factor is composed with \(\pi\). This proves orbit support for \(D\circ\ell\). Applying the same lemma to the difference between a lift of a translated test and a translated lift gives covariance.

## From the ambient space to the slice

Given \(T\) on the ambient orbit, \(D=T\circ P\) is left covariant and right invariant. The first property uses equivariance of \(\pi\) on the range, and the second uses right invariance of \(db\). Multiplying tests by \(\omega(g)\) reduces left covariance to invariance. `haarTensorFactorization` and test Fubini then give \(D=S\circ R\). A tensor with a normalized Haar test in the first variable, multiplied by \(\omega(g)\), gives a preimage under \(R\) preserving vanishing in the second variable. Using these preimages, right invariance yields full \(B\)-covariance of \(S\), and orbit support of \(T\) yields support of \(S\) on \(B y\). Consequently \(S\circ A=S\), and \(P\ell\) agrees with the identity on the orbit, giving the desired equality.
