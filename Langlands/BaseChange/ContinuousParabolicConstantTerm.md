# Ordinary parabolic descent for continuous compact tests

For a standard block parabolic \(P=MU\) of a general linear group and
a compact subgroup \(K\), `continuousParabolicConstantTerm` integrates
a test \(f\) over \(U \times K\). The integrand at \(m\) is
\(f(k^{-1} m u k)\), and a continuous weight on \(M\) multiplies the
result. The resulting function is continuous with compact support.
The map \((m,u)\mapsto mu\) is a closed embedding. If \(f(k^{-1}mu k)\)
is nonzero, \(mu\) belongs to the compact set of \(K\)-conjugates of
the support of \(f\). The inverse image of that compact set bounds
both the Levi and radical coordinates, and the compactly supported
partial integral is continuous.

`ContinuousParabolicOrbitalDescentStatement` gives an ordinary
orbital integral identity at a regular Levi element \(d\) with
ambient centralizer in \(M\). It assumes that the ambient centralizer
quotient measure is the pushforward of the Levi quotient measure
times the radical and compact measure, up to a positive constant
\(c\). It also assumes that the radical displacement
\(u\mapsto m^{-1}u^{-1}mu\) for each Levi conjugate \(m\) of \(d\)
scales the radical and compact measure by a constant \(s\) times
the weight at \(m\). The ambient orbital integral of \(f\) then
equals \(cs\) times the Levi orbital integral of the weighted
constant term.

The proof pulls the compact ambient orbital integrand back to the
product measure and applies Fubini there. In each fibre it uses the
radical displacement to express the conjugate of \(d\) in
constant-term coordinates. The two assumed measure formulas supply
the scalars in the identity. This is the integration step in the
split archimedean constant-term comparison of Henniart–Herb,
*Automorphic Induction for GL(n) (over Local Nonarchimedean Fields)*,
§7.7 (printed p. 169), with the quotient and displacement measure
formulas as explicit inputs.
