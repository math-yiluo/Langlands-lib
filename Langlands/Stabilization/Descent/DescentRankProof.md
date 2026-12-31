# The simple rank inequalities and their equality cases

`descentRank` proves [DescentRankStatement](DescentRank.md). The argument
starts with the allowed subsystems in `Fits`. These give the rank
constraints in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, III.6.1, pp. 376–379. Equality is used in III.6.2, p. 382.

## Comparing the two costs

Write \(b(n)=(n+1)(2n+1)\) for `BC` and \(c(n)=4n^2-1\) for `CB`.
For \(n\ge 2\) and \(d\ge 1\), the differences governing the proof are
\[
\begin{aligned}
 b(dn)-d b(n)&=(d-1)(2dn^2-1),\\
 c(m)-d c(n)&=4(m^2-d^2n^2)+(d-1)(4dn^2+1)\qquad (m\ge dn),\\
 c(n)-b(n)&=(n-2)(2n+1).
\end{aligned}
\]
Thus `copiesB` gives equality precisely when \(d=1\), `odd` when
\(d=1\) and \(m=n\), and `oddB` when \(n=2\). In Lean the strict cases
use polynomial expansion. For \(d\ge 2\), write \(d=2+a\), \(n=2+r\)
and, for the second comparison, \(m=dn+s\). After distributing the
natural-number subtraction in the second comparison, `ring_nf` and
`omega` prove the inequalities for nonnegative increments. For \(d=1\)
and \(m>n\), use strict monotonicity of squaring. The third comparison
uses the value at two and expansion about three.

## Induction on `Fits`

* For \(A_{2m}\), expand the dimension at \(m=dn+s\). Even at \(s=0\)
  it exceeds \(b(dn)\) by \(2(dn)^2+dn-1>0\).
* For \(A_{2m-1}\), `odd` compares \(d c(n)\) to the dimension \(c(m)\).
  The `BC` case also needs \(d b(n)\le d c(n)\). Since \(d>0\), equality
  in this extra step requires \(n=2\).
* For \(D_m\), `orthogonal` writes \(m=dn+1+s\). The dimension equals
  \(b(dn)\) for \(s=0\) and strictly exceeds it for \(s>0\). Together
  with `copiesB` this gives equality exactly for \(d=1,\ m=n+1\).
* In \(E_6\) the constraint \(dn\le 4\) bounds the classical cases by
  \(b(4)=45\) or \(c(4)=63\), both below 78. The single \(F_4\) in
  \(E_6\) and the single \(G_2\) in triality \(D_4\) attain 78 and 28
  respectively.

The `rankTwo` step uses \(b(2)=c(2)=15\) and checks that `Full` is the
same in both orientations for every host. Here equality is possible only
for one copy in \(A_3\), since the orthogonal case requires \(m\ge 4\).
In every branch equality is equivalent to \(d=1\) and `Full`.
