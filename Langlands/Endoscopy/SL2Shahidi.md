# Changing the Weyl lift in split rank one

AGIKMS v3, §2.6, pp. 48–51, compares (S1′) and (S2′) after reconciling
the Satake conventions. In the notation of §2.7, pp. 58–59, the standard
lift is $w=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
For the negative pinning the representative is $w^{\rm Sh}=w^{-1}$.
`shahidi_chart` proves by matrix multiplication that

$$
(w^{\rm Sh})^{-1} n(x)=m(-1) w^{-1} n(x).
$$

Keep the Whittaker datum fixed. In the negative root coordinate the same
character is described by $\psi'(x)=\psi(-x)=\overline{\psi(x)}$. The
functional in the comparison continues to use the original pinned chart
and phase. `shahidiJ` changes the representative in the intertwining integral.
Covariance gives $J^{\rm Sh}=\chi(-1)J$. The corresponding gamma factor
is $\gamma(s,\chi,\psi')=\chi(-1)\gamma(s,\chi,\psi)$, with the same
self-dual measure. The two signs cancel since $\chi(-1)^2=1$.

There is a single primitive dual root and the spectral argument is $s$.
The only extension in the Langlands factor is $F/F$. For this extension
induction of the trivial character is trivial and the trace is the identity,
so `splitLambda` uses the ratio of the same centered trivial-character
constant to itself. `ShahidiStatement` includes the assertion that this
ratio is one for each of the two characters. Thus the two expressions

$$
\lambda(F/F,\psi')^{-1}\gamma(s,\chi,\psi'),\qquad
\lambda(F/F,\psi)^{-1}\gamma(s,\chi,\psi')
$$

coincide. The statement asserts the coefficient identity on the strip and
its unique meromorphic version on families for the changed representative.
It gives no way to select the correct lambda argument for an extension on
which the two factors differ. This file proves the chart identity and states
the comparison without proof.
