# The induced isometric action on the negative ball

Write \(B\subset\mathbf C^r\) for the open negative-line ball and \(a\cdot z\) for the
fractional linear action of a matrix \(a\) preserving the signature form. The reflection
\(s_z=\texttt{ballReflection}(z)\) interchanges \(0\) and \(z\) and satisfies \(s_z^2=1\).
In particular,

\[
  k(a,z)=s_z a s_{a^{-1}\cdot z}
\]

preserves the form and fixes \(0\). `ballCocycle` defines \(k\), and `ballCocycle_mem`
proves that \(k(a,z)\) belongs to `ballStabilizerSet` for \(z\in B\). The fractional
linear composition law and \(s_{a^{-1}\cdot z}^2=1\) give
\(k(ab,z)=k(a,z)k(b,a^{-1}\cdot z)\) and \(k(1,z)=1\).

Let \(F\) be a complex normed space. `BallStabilizerAction` specifies an action \(\tau\)
given by ambient-matrix formulas with values in the continuous linear endomorphisms of
\(F\). On the stabilizer, \(\tau\) is a continuous unital, multiplicative map and its values
preserve the norm on \(F\). The measure \(\nu=\texttt{ballMeasure}(r)\) is concentrated on
\(B\) and invariant under the fractional maps. On \(L^2(\nu;F)\) the linear isometry
`ballInducedOperator` has the almost-everywhere formula

\[
  (U_a\varphi)(z)=\tau(k(a,z))\,\varphi(a^{-1}\cdot z).
\]

The construction composes `Lp.compMeasurePreservingₗᵢ` for \(z\mapsto a^{-1}\cdot z\)
with `Langlands.isometryFamilyLp` for \(z\mapsto\tau(k(a,z))\). Continuity of the section,
the fractional map on its chart, and \(\tau\) on the stabilizer give almost-everywhere
strong measurability for the second operator. Pullback by a measure-preserving map
respects almost-everywhere equality, so the cocycle identity yields \(U_{ab}=U_a U_b\).
For a group homomorphism \(m\) into the form-preserving matrices, `ballInduced` packages
\(g\mapsto U_{m(g)}\) as a monoid homomorphism into continuous linear endomorphisms of
\(L^2(\nu;F)\). Each operator has inverse \(U_{m(g^{-1})}\) and preserves the norm.
