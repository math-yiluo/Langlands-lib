# Testing degree-zero cup classes for invertibility

Let \(K\) be algebraically closed of positive characteristic distinct from the
prime \(\ell\), and let \(X\) be separated and of finite type over \(K\).
`CupUnitStatement` concerns a class \(x\) in `cupGroup ℓ X 0` and its image
\(a\) in the total cup ring, the graded endomorphism ring of the tensor unit
in `Db ℓ X.left`. It states
\[
  a\in H^*(X)^\times \quad\Longleftrightarrow\quad
  s^*a\ne 0 \quad\text{for every }s\colon\operatorname{Spec} K\to X
  \text{ over } K .
\]
Here \(s^*\) is `cupPullback`. The criterion applies to disconnected schemes
and includes the empty scheme, for which the pointwise condition is vacuous.

This is an auxiliary criterion for an approach to Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Proposition 7.5.1, p. 122. In a Künneth expansion
of the action pullback of a hyperplane power, the coefficient of the top
exterior monomial has degree zero. The criterion reduces its invertibility
to a nonvanishing test on individual orbits. The statement contains no
assertion about the nonvanishing of that particular coefficient.
