# A uniform bound for permutation determinants

`Langlands.GroupScheme.PermutationOrder.uniform_bound` is the elementary
estimate needed to combine a torus determinant and a Bruhat sum. Fix \(d\).
For \(r\le d\) let \(M\) be the permutation matrix of a permutation on \(r\)
letters with \(m\) fixed points. For every positive integer \(q\) and real
\(0\le E\le d!/q^2\), the proof bounds
\[
 \left|\frac{|\det(qI-M)|}{q^r}(1+m/q+E)-1\right|
 \le \frac{C_d}{q^2}.
\]

Write \(P(X)=\det(I-XM)\) over \(\mathbb R\) and put \(t=1/q\).
`normalized_det` casts the integer determinant to \(\mathbb R\), applies
the determinant scaling formula and identifies the normalized absolute
determinant with \(|P(t)|\).

The polynomial \(P\) is the reverse characteristic polynomial. Its
constant coefficient is one and its linear coefficient is
\(-\operatorname{tr}M=-m\). Thus \(P(X)(1+mX)-1=X^2 Q(X)\) for some
polynomial \(Q\), by the coefficient criterion for divisibility by \(X^2\).
Since \(1+mt+E\ge 0\), the reverse triangle inequality bounds the left side
by
\[
  |P(t)(1+mt+E)-1|
   \le t^2 |Q(t)| + |P(t)|E.
\]
On \([0,1]\) each polynomial is bounded in absolute value by the sum of the
absolute values of its coefficients. This gives a constant for each
permutation. The pairs consisting of \(r\le d\) and a permutation on \(r\)
letters form a finite type, so one upper bound works for all pairs. Taking
its absolute value plus one gives a strictly positive constant, including
when \(d=0\).
