# Order of characteristic coefficients on the disc

Let $A$ be an $n$ by $n$ matrix over $k[[t]]$ for a field $k$, and
let $m$ be the rank of $A$ modulo $t$. `DiscCharpolyOrderStatement`
says that for natural numbers $r$ and $d$ with $m+r+d\le n$, the
coefficient of $Z^r$ in $\det(ZI-A)$ is divisible by $t^d$.
The element `PowerSeries.X` denotes $t$.

This elementary consequence of determinant multilinearity is a derived
step for the study of nonregular elements in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Proposition 3.7.1, pp. 46–47, in relation to
the discriminant of §1.10.1, p. 20. The intended specialization uses the
adjoint matrix with $r$ the group rank and $d=2$. The identification of
a characteristic coefficient with a discriminant is a separate question.
