# Rank inequalities in the nonstandard induction

The last part of the proof in Mœglin–Waldspurger, vol. 1, III.6.1,
pp. 378–379, reduces the weak induction bound to inequalities on the
ranks. The proof on p. 382 of III.6.2 considers equality. These are
the calculations needed for the strict bound used on p. 830 of vol. 2,
VII.5.9. The lemma about strictness is printed immediately before the
heading III.6.3 on p. 383.

`Fits` records the cases that remain after the subsystem exclusions.
Here \(d>0\) is the number of orthogonal copies, \(n\) the rank of a
classical nonconstant elementary triple, and \(m\) the index in the
ambient type. `BC` has first type \(B_n\), second type \(C_n\), and
cost \((n+1)(2n+1)\). The reverse `CB` has cost \(4n^2-1\). These
are the integers of III.6.1, p. 376, as in `NonstandardBound`.
The two orientations are interchangeable at rank two.

| Ambient type | Dimension | Conditions for the nonconstant triples | Equality cases |
| --- | ---: | --- | --- |
| \(A_{2m}\) | \((2m+1)^2-1\) | `BC`, \(dn\le m\) | none |
| \(A_{2m-1}\) | \(4m^2-1\) | `BC` or `CB`, \(dn\le m\) | `CB` with \(m=n\), or `BC` with \(m=n=2\) |
| \(D_m\), \(m\ge4\) | \(m(2m-1)\) | `BC`, \(dn<m\) | \(m=n+1\) |
| \(E_6\) | 78 | classical with \(dn\le4\), or one \(F_4\) | \(F_4\) |
| \(D_4\) with triality | 28 | one \(G_2\) | \(G_2\) |

`DescentRankStatement` asserts that \(d\) times the elementary cost
is at most the displayed dimension. Equality holds exactly when
\(d=1\) and the numerical configuration is in the last column (`Full`).
The rank-two convention applies throughout. This is a numerical lemma.
It assumes the allowed subsystem cases and does not identify a parameter
or a root embedding from the ranks alone.
