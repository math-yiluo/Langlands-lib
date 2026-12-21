# Cancelling common root factors in real logarithmic coordinates

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2 (pp. 185–186) and II.1.5 (pp. 194–196, especially p. 195
after (2)), compare Arthur's factors with the modified ones by grouping
positive multiples of an indivisible root. V.1.3 (p. 474) uses the modification
over the reals. `RootComparisonStatement` isolates the cancellation in this
comparison and makes smoothness explicit in the real exponential chart.

Write \(T\) for the distinct nonzero restrictions of \(R\) to \(a\). Assume
that each \(\delta\in T\) is a positive integral multiple of a unique
\(\alpha\in I\subseteq T\). The coefficient function \(d:a\to a\) has sum
zero over each set of positive multiples in \(T\). In `Weighted.comparisonFamily`
one takes the difference of the two projected coefficients. The sum identity
is a hypothesis here.

For a logarithm \(H\in a\) write \(x=\langle\alpha,H\rangle\).
`expRootBase` is \(B_H(\alpha)=|e^x-e^{-x}|\). For \(n>0\) the finite sum

\[
  u_n(x)=\sum_{i=0}^{n-1}e^{ix}e^{-(n-1-i)x}
\]

uses the integer index \(i\) and real exponentials. `multipleScale` defines
this sum. For \(n\alpha\in T\) the statement gives
\(B_H(n\alpha)=u_n(x)B_H(\alpha)\) and \(u_n(0)=n\).
`residualBase` uses a chosen such representation to return \(u_n(x)\),
with default one if there is no representation.

For each chamber \(S\), take `Weighted.correctionFamily` with coefficients
\(d\), at the usual half imaginary parameter. The product with residual
bases is smooth jointly in \(H\) and the real dual parameter \(\Lambda\).
It agrees with the product using \(B_H\) whenever \(H\) avoids the root
walls of \(T\). The filter of such \(H\) tending to zero is nontrivial.
For each fixed \(\Lambda\) both the chamber product with \(B_H\) and the
finite expression `GMFamily.dPrime` formed from it (for any index \(Q\))
tend to the corresponding residual expressions at zero.

The last conclusion uses the Library convention for inversion at zero in
the finite expression. It does not evaluate a removable singularity in
\(\Lambda\) or interchange the height and spectral limits.
