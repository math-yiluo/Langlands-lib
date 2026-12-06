# Tangent eigenvalues and characters of paired idempotent tori

Let \(P\) be an idempotent in a scalar extension of an algebra with involution
\(\sigma\), and suppose \(P\) commutes with \(\sigma(P)\).
`pairedIdempotentTorusPoint` assigns to a scalar unit \(u\) the multiplier-one
point with algebra coordinate

\[
  \bigl(1+(u-1)P\bigr)\bigl(1+(u^{-1}-1)\sigma(P)\bigr).
\]

The construction uses `idempotentUnit` from `SimilitudeIdempotentTorus` and
allows the algebra and the coefficient space to lie in independent universes.
The tangent is \(P-\sigma(P)\), obtained by evaluating at \(1+\varepsilon\)
in the dual numbers.

For an algebraic representation and a dual eigenfunctional \(\ell\) of this
tangent with eigenvalue \(b\), apply \(\ell\) to the action of the universal torus
point on a fixed vector. This gives a Laurent polynomial \(p(T)\). Evaluating
at \(u(1+\varepsilon)\) produces the Euler derivative \(Tp'(T)\) as the
infinitesimal coefficient. The tangent eigenvalue equation therefore gives
\(Tp'=bp\), since Laurent polynomials over an infinite field are determined by
their values on units.

`exists_int_eigenvalue_tangentDifferential_pairedIdempotentTorus` chooses a vector
on which \(\ell\) is nonzero. Its Laurent polynomial is nonzero at \(1\), so a
nonzero coefficient of \(T^m\) gives \(b=m\) in the field.
`apply_act_pairedIdempotentTorusPoint_of_tangentDifferential` uses characteristic
zero to show that only the degree \(m\) can occur when \(b=m\). Evaluation at
\(1\) gives its coefficient \(\ell(v)\), so the linear functional transforms by
the power character \(u^m\).

`tangentDifferential_pairedIdempotentTorus` gives the forward differentiation
formula for a vector on which the torus acts by \(u^m\). It identifies the
Laurent coefficients against linear functionals and evaluates at
\(1+\varepsilon\).
