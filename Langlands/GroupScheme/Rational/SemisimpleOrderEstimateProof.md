# Uniform order of a semisimple group over a finite field

`Langlands.GroupScheme.semisimpleOrderEstimate` proves
`Langlands.GroupScheme.SemisimpleOrderEstimateStatement`. For each Lie
dimension \(d\) it gives \(C_d>0\) such that every semisimple group \(G\)
of this dimension over a finite field \(k\) of cardinality \(q\) satisfies
\[
  \left|\frac{\#G(k)}{q^d}-1\right|\le \frac{C_d}{q^2}.
\]

Choose a maximal split torus \(S\) and a maximal torus \(T\) containing it.
Finite-field quasi-splitness implies \(T=Z_G(S)\). Choose a generic
cocharacter of \(S\) to define the positive relative roots. Write \(r\)
for the Lie dimension of \(T\), and \(m\) for the number of simple relative
roots with one-dimensional weight space. The dimension formula expresses
\(d-r\) as twice the sum of the positive root multiplicities, so \(r\le d\).

The normalized Bruhat count `bruhatFirstOrder` gives
\[
  \frac{\#G(k)}{q^d}
   =\frac{\#T(k)}{q^r}(1+m/q+E),\qquad 0\le E\le d!/q^2.
\]
The determinant formula `semisimpleTorusOrder` expresses \(\#T(k)\) as
\(|\det(qI-M)|\) for a permutation matrix \(M\) on \(r\) letters with
exactly \(m\) fixed points. The trace therefore cancels the first-order
Bruhat contribution in `PermutationOrder.uniform_bound`. Its constant was
chosen using only \(d\), before choosing the field or the group.

The proof uses the relative root system over \(k\) and the absolute
simple roots over a splitting field. It imposes no splitness, characteristic
or simply connectedness hypothesis on \(G\) beyond the stated conditions.
