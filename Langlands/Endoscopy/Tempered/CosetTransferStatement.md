# Finite systems for Lie algebra transfer

`CosetTransferStatement` is a sufficient criterion for existence and Fourier
compatibility of `LieMatches A B`. These are the first and third clauses of
`Transfers` for the indicated Fourier operators. The criterion is derived for
the use of Lie algebra transfer in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, Appendix D.3, pp. 183–185, and
D.4, pp. 188–189. The finite equations below are an internal reduction. Their
validity for specific endoscopic data is a separate geometric problem.

Let \(A_q,B_q\) be the weighted rows of rational orbits on \(Y,Z\) from
`OrbitMatchingStatement`, with quotient measures and integrability on tests as
in `OrbitTerm`. Write \(A_q[f]\) for `OrbitRow.sumOn`, the sum of weighted
integrals of \(f(g^{-1}X)\) over the left quotients by stabilizers, with
\(g^{-1}X\) denoting the action. For a `LatticeCoset` \(a=(x,L)\), where
\(L\) is compact and open, the two entries `volume` and `gauss` are

\[
 V_q(a)=A_q[1_{x+L}],\qquad
 W_q(a)=A_q[1_{L^\perp}(y)e(y,x)\,dY(L)].
\]

Here \(dY\) is additive Haar measure and \(e\) is a self-dual bicharacter.
Use primes for the entries from \(B\) with \(dZ,e'\). Each additive group
admits arbitrarily small and arbitrarily large compact open subgroups.

* `CosetVolumes` fixes for each \(a\) a finite family \(b_i\) on the other
  side. On each finite set of rows there are coefficients \(c_i\) satisfying
  \(V_q(a)=\sum_i c_i V'_q(b_i)\) throughout that set. The family stays fixed
  as the set of rows varies.
* `CosetIntegrals` fixes a row \(q\) and any finite sets of cosets on the two
  sides. A single finite linear combination of the paired volume rows
  \((V_i,V'_i)\) restricts to \((\gamma W_q,W'_q)\) on these sets.

Under these assumptions each Schwartz–Bruhat function \(\phi\) has a match
\(\psi\). For every matching pair, \(\gamma\widehat\phi\) matches
\(\widehat\psi\), with the positive bicharacter convention in
`bicharacterFourierSB`. The scalar multiplies the source transform. The
statement leaves its evaluation and the normalization of the two measures to
the application.
