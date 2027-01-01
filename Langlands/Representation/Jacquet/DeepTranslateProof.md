# Comparing traces after a contracting translation

`Langlands.Jacquet.deepTranslate` proves
[`DeepTranslateStatement`](DeepTranslate.md). For all sufficiently large
\(n\), the twisted trace of `DeepLevel.lift` on \(V\) equals the twisted
trace of \(t_n(h)=f(a^{-n}h)\) on the Jacquet quotient \(W\).

The motivation is the character comparison for deep central translates in
Bin Xu, *On the cuspidal support of discrete series for p-adic quasisplit
Sp(N) and SO(N)*, Appendix C, `1504.08364.tex` lines 2711–2740
(`xu-cuspidal-support-1504-08364-tex`, SHA-256
`9e70818be55e484d4f59d1a6f0b5868508b31c7e43c516f087b4669e50866ed6`).
Xu applies Casselman's formula to character values for unnormalized
Jacquet modules. Here the comparison of integrated tests follows directly
from compact averaging and the contraction hypotheses in `DeepLevel`.
The character \(\delta\) in the quotient action accounts for normalization.

## The two operators

Write \(q:V\to W\) for the given quotient and \(g=\iota(a)\). Put
\[
 X=(\rho\circ\iota)(\delta f)A,\qquad S=\sigma(f)B,\qquad
 R=V^K,\qquad D_n=\sigma(a^n).
\]
Here the test functions act by integration. In `descends`, passing the
linear map \(q\) through the algebraic integral replaces
\(\delta(h)q\rho(\iota(h))\) by \(\sigma(h)q\).
Using \(qA=Bq\) then gives \(qX=Sq\).
The image of \(X\) is fixed by \(K\cap\iota(H)\) by left invariance of
the test and triviality of the weight on \(\iota^{-1}K\).

Let \(e:V\to R\) be compact averaging, \(j:R\hookrightarrow V\) the
inclusion and \(P_n=\delta(a^n)e\rho(g^n)\).
`lift_action` uses `Homomorphism.heckeAction_rightModule` and the
normalized indicator formula to identify the lifted operator, including
the twist, with \(jP_nX\). Indeed,
\(\delta(h)t_n(h)=\delta(a^n)(\delta f)(a^{-n}h)\), and
`integratedAction_leftTranslate` turns the translation into the action
of \(g^n\) before averaging. The same translation formula on \(W\)
gives \(D_n S\).

## Pointwise contraction

For each vector the following conclusions hold once \(n\) is large enough.

* `kill` gives \(P_n v=0\) for \(v\in\ker q\). For a generator
  \(\rho(x)y-y\) with \(x\in N\), `eventually_mem` gives
  \(g^n x g^{-n}\in K\) for all sufficiently large \(n\).
  The average absorbs this element, so \(e\rho(g^nx)y=e\rho(g^n)y\).
  Span induction gives the claim for all \(N\)-relations.
* `preserve` shows that if \(K\cap\iota(H)\) fixes \(v\), then
  \(qje\rho(g^n)v=q\rho(g^n)v\). By `exists_pow_lower_fixed`,
  \(K\cap\bar N\) fixes \(\rho(g^r)v\) for some \(r\).
  Conjugating by \(g^{-(n-r)}\) as in `lower_pow` extends this to
  every \(n\ge r\). For \(k\in K\), factor \(k^{-1}=lmu\) with factors
  in \(K\cap\bar N\), \(K\cap\iota(H)\) and \(K\cap N\), respectively.
  In \(k=u^{-1}m^{-1}l^{-1}\), the first two factors to act fix the
  translate by the preceding argument and `levi_pow`. The map \(q\)
  absorbs \(u^{-1}\) since its kernel is the space of \(N\)-relations.
  Thus \(q\) is constant on the entire \(K\)-orbit and takes the same
  value on the average. Applying this to \(Xv\) with the scalar weight
  gives \(qjP_nXv=D_nSqv\).

## A common bound and the trace

For `trace_compare`, let \(F=\operatorname{im} S\), with inclusion
\(i:F\hookrightarrow W\), and write \(S=iS'\). Admissibility makes both
\(R\) and \(F\) finite dimensional. Choose a linear section \(s\) of the
surjection \(S'q:V\to F\). Put \(B_0=S'qj\) and \(A_n=P_nXs\).
For \(x\in R\), the difference \(Xjx-XsB_0x\) belongs to \(\ker q\).
The two contraction results, applied on finite bases of \(R\) and \(F\),
therefore give simultaneous identities for all sufficiently large \(n\),
\[
 P_nXj=A_nB_0,\qquad qjA_n=D_n i.
\]
Factoring the two finite-rank traces through \(R\) and \(F\) reduces
the comparison to
\[
 \operatorname{tr}_R(A_nB_0)=\operatorname{tr}_F(B_0A_n)
 =\operatorname{tr}_F(S'D_n i).
\]
The first equality is `LinearMap.trace_comp_comm'`, and the second uses
\(B_0A_n=S'qjA_n\). In `FiniteRankEnd.trace_eq_of_factorization` the
factorizations are \(j(P_nX)\) and \((D_n i)S'\). Thus one common depth
bound on the two finite bases suffices even when \(V\) and \(W\) are
infinite dimensional.
