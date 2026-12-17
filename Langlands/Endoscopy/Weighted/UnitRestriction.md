# Restricting a twisted unit integral to the connected centralizer

`UnitRestrictionStatement` isolates the change of quotient in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.4, p. 145, from (2)
to (3) and the substitution of the lattice indicator immediately following
(3). It states the integration step conditional on the support and measure
identifications. The discriminant and the inverse component index outside
the integral in (2) are omitted on both sides.

Write \(j:D\hookrightarrow G\) for the closed embedding. In the intended
application \(D\) is the group of rational points of the connected
centralizer of the prime-to-\(p\) part of \(\delta\). On the smaller side
we use an action on \(L\), a point \(X\) and a subset \(k\) of \(L\),
intended for the adjoint action, the logarithm and the hyperspecial Lie
lattice. The subgroup \(S\) used on the large side centralizes \(\delta\)
and equals the image of \(T=\operatorname{Stab}_D(X)\). It may be smaller
than the full stabilizer of \(\delta\).

For \(f(g)=1_{\widetilde K}(g^{-1}\delta g)\), assume that \(f\) vanishes
outside \(j(D)K\) and that \(f(j(d))=1_k(d^{-1}X)\), where \(d^{-1}X\)
denotes the action. The character is trivial on \(S\) and \(K\), and
the weight is left \(S\)-invariant and right \(K\)-invariant. The
product \(f\omega v\) is measurable and its descent is integrable.
`restrictedWeight` descends \(d\mapsto\omega(j(d))v(j(d))\) to the left
quotient by \(T\). The asserted equality is
\[
 \int_{S\backslash G} f(g)\omega(g)v(g)\,d\dot g
 =
 \int_{T\backslash D} 1_k(d^{-1}X)\omega(j(d))v(j(d))\,d\dot d .
\]

Both quotient measures satisfy `QuotientIntegration.IsCompatible`.
The stabilizer measures have equal pushforwards to \(G\), and \(K\)
and \(j^{-1}(K)\) have mass one in their respective groups. In
`IsCompatible.integral_descend_eq_of_compactOpen` the outer coefficient
is the reciprocal mass of \(j^{-1}(K)\). The inner average uses the
mass of \(K\). The equality of twisted cosets in `TwistedUnit.normalizes`
makes the indicator invariant under conjugation by \(K\), so the average
is of a constant on \(K\). These are the two volume normalizations behind
the coefficient one. This statement does not establish the geometric
support conditions, the comparison of discriminants, or the subsequent
splitting of the weight.
