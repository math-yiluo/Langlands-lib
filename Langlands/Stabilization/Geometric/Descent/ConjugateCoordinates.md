# Regular coordinates of geometric conjugates

The comparison of bounded stable lifts in Arthur, *A stable trace formula II*, §2, p. 27, calls for control of boundedness away from $S$ when a rational point is moved by geometric conjugation. This module gives an algebraic lemma for that purpose.

Let $G$ be an affine group scheme over a field $F$, let $L/F$ be a field extension and fix $g\in G(L)$. For every $a\in F[G]$, `exists_regular` produces $b\in F[G]$ such that $a(y)=b(x)$ whenever $x,y\in G(F)$ and $gxg^{-1}=y$ over $L$. One $b$ works for all these pairs, in particular for all their simultaneous powers.

Conjugate the generic point over $F[G]\otimes_F L$. The map `specialize` evaluates the first tensor factor at the given rational point and leaves coefficients in the second factor unchanged. Naturality of coordinates gives `conjugated_apply`. Evaluating $a$ on this generic conjugate gives a tensor. Choose an $F$-linear retraction of $L$ onto $F$. By tensor induction `contract` shows that applying this retraction after specialization is evaluation of a single regular function $b$ over $F$. On rational outputs the retraction recovers the original coordinate. This proof only compares values on the indicated pairs. It requires no descent of the inner automorphism to $F$.
