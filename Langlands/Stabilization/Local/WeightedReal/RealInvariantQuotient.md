# Real invariant tests of almost compact support

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.2, pp. 468–469, defines \(I_{ac}\) by the vanishing of
all strongly regular orbital integrals and identifies it with the compatible
families \(IP\). `RealInvariantQuotientStatement` gives the regular orbital
part of this construction in one real twisted chart.

## Chart and orbital measures

Choose a base point in the twisted space. Write \(G(\mathbb R)\) for the
coordinates in the resulting left torsor chart and \(\alpha\) for the
automorphism at the base point. `realHeight` uses a finite family of
\(\alpha\)-fixed rational characters and a real vector \(a\) of base point
coordinates. In these coordinates
\[
 H_i(x)=a_i+\log|\chi_i(x)|.
\]
Taking a basis of the fixed character lattice gives the usual affine height
coordinates. The statement works for every such family, even an empty one,
and requires smoothness of this explicit map in the real Lie chart.

`Transfer.Archimedean.SourceData` supplies the group hypotheses, the
continuous twisting character and the measures. `SimultaneousTransfer.Regular`
requires a semisimple point with commutative centralizer and torus identity
component. For each such \(p\), let \(Z_p\) be its full twisted stabilizer
on real points. `realSourceForm` bundles `Transfer.Archimedean.sourceOrbital`
as a linear form. Its value on \(f\) is
\[
 O_p(f)=\int_{Z_p\backslash G(\mathbb R)}
     \omega(x) f(x^{-1}p\alpha(x))\,d\dot x
\]
when \(\omega\) is trivial on \(Z_p\), and zero otherwise. The quotient
measure comes from the Weil formula with the specified ambient and stabilizer
Haar measures. `sourceRestriction` is the integrand on the left quotient.
The formula uses the raw integral, without a discriminant or component index.
Multiplying a regular form by a nonzero scalar at that point preserves its
kernel and the cutoff formula below. Comparing measures for different
stabilizers and identifying normalized numerical values are separate questions.

## Cutoffs and the quotient

The archimedean transfer input `Transfer.Archimedean.OrbitalStatement`
provides absolute convergence on compact tests. The orbital measure input
`WeightedReal.OrbitalDensityStatement` is used at the actual quotient orbit
map and the weight obtained with the constant function one. Both results
are explicit premises. The claim uses no induction on triplets.

Put \(K=\bigcap_p\ker O_p\) on compact tests (`realSourceKernel`).
`realIac` is the quotient of `almostCompact` by the subspace on which
every cutoff has class zero modulo \(K\). The statement asserts continuity
of the compact forms and continuous linear extension by the same absolutely
convergent integral on almost compact tests, with
\[
 O_p((b\circ H)f)=b(H(p))O_p(f).
\]
It identifies this cutoff kernel with the common kernel of the extended
regular integrals. Both kernels are closed. For the quotient topology from
`almostCompactTopology`, `quotientCutoffs` is a closed embedding into the
product of the compact quotients. Its image consists precisely of families
\((\phi_b)_b\) satisfying
\(M_c\phi_b=M_b\phi_c\), where \(M_b\) is multiplication by \(b\circ H\)
on the compact quotient. This assertion concerns strongly regular tests
and leaves the singular orbital extensions of V.1.3 separate.
