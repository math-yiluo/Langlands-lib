# Integrality of a matrix exponential pair

`IntegralExponential.integral_iff` is a matrix lemma for the lattice criterion
in `Langlands.Endoscopy.Weighted.HyperspecialExponential`. Let \(F\) be a
characteristic-zero nonarchimedean local field, \(\mathcal O\) its valuation
ring, \(\pi\) a uniformizer, \(p\) the residue characteristic and
\(e=\operatorname{ord}_F(p)\). Suppose \(de+1<p\), \(A\) is a \(d\)-by-\(d\)
matrix over \(F\), \(A^n\to0\), and the exponential series of \(A\) sums
to an invertible matrix \(B\). Then \(A\) has entries in \(\mathcal O\) if
and only if both \(B\) and \(B^{-1}\) do. `integral_fin_one` also shows that
topological nilpotence alone implies integrality in dimension one.

## Proof

The following argument uses the dimension bound in `WaldspurgerBound`.
Bounded powers give an integral characteristic polynomial and an integral
conjugate of \(A\). Its reduction is nilpotent, since its powers tend to zero
and the maximal ideal is open. Thus every coefficient below the leading
term of the characteristic polynomial is in the maximal ideal.
Cayley–Hamilton gives \(\pi^{-1}A^d\in S=\mathcal O[A]\).

For \(m\ge2\) put \(t=e v_p(m!)\). The strict Legendre estimate
\((p-1)v_p(m!)<m\) gives \(dt+2\le m\) when \(v_p(m!)>0\), and this also
holds when \(v_p(m!)=0\). Consequently
\[
  \frac{A^{m-2}}{m!}=\frac{\pi^t}{m!}
  (\pi^{-1}A^d)^t A^{m-2-dt}\in S.
\]
Since \(A\) is integral over \(\mathcal O\), \(S\) is a finite module and
compact. The exponential tail therefore belongs to the closed set \(A^2 S\).
Write \(B-1=A+A^2 C=AD\) where \(C\in S\) and \(D=1+AC\).

For a fixed matrix \(Z\), all \(A^k Z\) are integral for large \(k\).
If this is known for every exponent greater than \(k\), every matrix in
\(A^{k+1} S Z\) is integral by the spanning description of \(S\).
Thus it suffices at each step to find one integral representative of
\(A^k Z\) modulo \(A^{k+1} S Z\).

* Given integral \(B\), take \(Z=1\). The representative is
  \((B-1)^k=A^kD^k\), since \(D^k-1=AC\sum_{j<k}D^j\).
  Descent to \(k=1\) gives integral \(A\).
* Given integral \(A\), all of \(S\) is integral, hence so is \(B\).
  Take \(Z=B^{-1}\). The representative is
  \(A^k=A^k Z + A^{k+1}D Z\). Descent to \(k=0\) gives integral \(B^{-1}\).
