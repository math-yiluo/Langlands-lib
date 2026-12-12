# Proof: the uniform majorant on the opposite radical from its integrability

The theorem `oppositeRadicalXiMajorantReduction R` proves
`OppositeRadicalXiMajorantReductionStatement R`: the integrability statement
`OppositeRadicalXiIntegrableStatement R` implies `OppositeRadicalXiMajorantStatement R`.
It uses only the standard axioms.

Notation: \(P\) is a parabolic pair of \(G\), \(K\) the maximal compact subgroup,
\(M={}^0Z_G(A)\) with maximal compact subgroup \(K_M=K\cap M\)
(`ParabolicPair.zeroLevi_maximalCompact`) and Iwasawa coordinates \(d\). For
\(x\in G\), `compactPart x` \(=k\in K\) and `inducingPart x` \(=s\in Z_G(A)N\) satisfy
\(x=ks\) (`compactPart_mul_inducingPart`); write \(H(s)\) for
`splitCoord (inducingLevi s)` and \(m(s)\) for `zeroLeviPart (inducingLevi s)`, and

\[
f(x)=e^{-(\eta+\rho)(H(s))}\,\Xi_M\bigl(m(s)\bigr),\qquad s=\texttt{inducingPart}\,x .
\]

## Auxiliary results

- `RealReductiveGroup.IwasawaCoordinates.exists_iwasawaLogModulus_le_of_isCompact`:
  for Iwasawa coordinates \(d\) of any real reductive group and a compact set
  \(\omega\), the modulus `iwasawaLogModulus` \(y\mapsto\sup_{k\in K}|\rho(\log a(ky))|\) is
  bounded above on \(\omega\). The continuous function \(g\mapsto|\rho(\log a(g))|\) is
  bounded on the compact set \(K\omega\), and each \(ky\) lies in \(K\omega\).

- `ParabolicPair.exists_inducingPart_mul_eq g x`: with \(k\) the \(K\)-component of
  \(x\), \(s=\texttt{inducingPart}\,x\) and \(s'=\texttt{inducingPart}(gk)\), there is
  \(m_0\in Z_G(A)N\) lying in \(M\) and in \(K\) with
  \(\texttt{inducingPart}(gx)=m_0\,s'\,s\). Indeed, with \(gk=k's'\) and \(gx=k''s''\), one has
  \(k''s''=gks=k's's\), so \(m_0:=s''(s's)^{-1}=k''^{-1}k'\) lies in \(K\) and in
  \(Z_G(A)N\), hence in \(M\) (`mem_zeroLeviSubgroup_of_mem_inducing`).

- `ParabolicPair.xiMajorant_mul_le`: for \(M\) of inner type and \(g,x\in G\),

  \[
  f(gx)\le e^{-(\eta+\rho)(H(s'))}\;e^{\,\texttt{iwasawaLogModulus}(m(s')^{-1})}\;f(x).
  \]

  Since `inducingLevi` and `zeroLeviPart` are homomorphisms and `splitCoord` is
  additive (`splitCoord_mul`), the factorization above gives
  \(H(s'')=H(m_0)+H(s')+H(s)\) with \(H(m_0)=0\) (`splitCoord_inducingLevi_of_mem`), and
  \(m(s'')=m_0\,m(s')\,m(s)\), using `inducingLevi_eq` and `zeroLeviPart_of_mem` for
  \(m(m_0)=m_0\). Left \(K_M\)-invariance of \(\Xi_M\) (`sphericalXi_compact_mul`) removes
  \(m_0\). The translation estimate `abs_log_sphericalXi_mul_left_sub_le` (which needs
  \(M\) of inner type) gives
  \(\log\Xi_M(m(s')m(s))\le\log\Xi_M(m(s))+\texttt{iwasawaLogModulus}(m(s')^{-1})\), and
  exponentiating, with \(\Xi_M>0\) (`sphericalXi_pos`), gives the bound.

## Main proof

Assume the integrability statement and fix \(G\) of inner type, \(P\), \(d\), \(\eta\) in
the open positive chamber, a Haar measure \(\mu\) on \(\overline N\) and a compact
\(C\subseteq G\). The group \(M\) is of inner type by `ParabolicPair.zeroLevi_isInnerType`
applied to `ParabolicPair.leviGroup_isInnerType adjointTorusCentralizerStatement`.

1. The set \(W=KCK\subseteq G\) is compact, and its preimage \(T\) in the closed subgroup
   \(Z_G(A)N\) (`isClosed_inducingSubgroup`) is compact. For \(g\in C\) and \(k\in K\),
   \(s'=\texttt{inducingPart}(gk)=k'^{-1}gk\) lies in \(T\).
2. The continuous function \(s\mapsto e^{-(\eta+\rho)(H(s))}\) on \(Z_G(A)N\)
   (`continuous_splitCoord`, `continuous_inducingLevi`) is bounded on \(T\) by some
   \(B_1\). The image \(\omega\) of \(T\) under \(s\mapsto m(s)^{-1}\) is compact
   (`continuous_zeroLeviPart`), so `iwasawaLogModulus` is bounded on \(\omega\) by some
   \(B_2\).
3. The majorant is \(h=\max(B_1,0)\,e^{B_2}\,f\) restricted to \(\overline N\). It is
   integrable by the hypothesis and `Integrable.const_mul`. For \(g\in C\) and
   \(\bar n\in\overline N\), `xiMajorant_mul_le` with \(x=\bar n\) gives
   \(f(g\bar n)\le e^{-(\eta+\rho)(H(s'))}e^{\texttt{iwasawaLogModulus}(m(s')^{-1})}f(\bar n)\)
   with \(s'\in T\), and the two factors are at most \(\max(B_1,0)\) and \(e^{B_2}\), while
   \(f(\bar n)\ge0\).

This is the standard passage from a single point to compact sets of left translates
behind the uniformity in Borel and Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, second edition (2000),
Lemma IV.4.2, printed p. 84.
