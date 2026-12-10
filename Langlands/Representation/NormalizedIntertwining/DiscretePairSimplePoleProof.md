# Simple poles of the normalized transposition

`discretePairSimplePole` proves `DiscretePairSimplePoleStatement`, the
p-adic simplicity assertion in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)* (1989), §I.4, Lemma (i), pp. 611–612.
At a parameter \(s\) satisfying the pole condition, it constructs a
normalized presentation and a presentation regular at \(s\) of the family
multiplied by \(1-q^{(s_0-s_1)-(t_0-t_1)}\).

Write \(X=q^{-(t_0-t_1)}\), \(x=q^{-(s_0-s_1)}\), and \(f=1-X/x\).
The compact integral has an unnormalized presentation with denominator
the cut polynomial \(B(X)\) times a regular open-cell scalar power, which
is nonzero at \(s\). If \(B(x)=0\), the cut root theorem splits off \(f\)
and gives a cofactor nonzero at \(x\). The root lies on one of the cut
lines. The imaginary twist in the pole condition then gives \(L(x)=0\)
by `discretePairCutLPolynomial`, where \(L\) is the reciprocal
Rankin–Selberg polynomial. This cancels \(f\) against the unshifted
normalizing factor.

The other normalizing polynomial is \(S(X)=L(q^{-1}X)\). The root
multiplicity bound for \(L\) lets the proof remove \(f\) from \(S\) if
\(S(x)=0\). These steps give polynomials \(A,D\) with \(D(x)\ne0\) and
\(SBA=DfL\). The proof evaluates these polynomials as regular functions
of the block characters. It scales the unnormalized numerator by
\(A\) and the epsilon monomial and takes the new denominator to be
\(D\) times the open-cell scalar power. This denominator is nonzero
at \(s\), and the polynomial identity proves the cleared equality with
the normalized presentation at every parameter.
