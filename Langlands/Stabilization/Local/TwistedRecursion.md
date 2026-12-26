# The compact weighted row at a twisted Levi point

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VIII.1.9(1)–(3), pp. 954–955, defines the compact recursion with the uncorrected distribution of vol. 1, II.1.5, pp. 194–196. Here the variable is a rational point \(p\) of the fixed twisted Levi, with centralizer measures included in the point models. `PointFamily` gives the data of [the modified limit](TwistedSingular.md) at every point and ambient level. It requires eventual integrability and scalar convergence. `value` evaluates that limit. `form` chooses the linear map with these values if it exists, with a default of zero. The first conclusion of `TwistedRecursionStatement` ensures the choice always gives the specified values.

For compact maps \(c\phi_l^g\) of a `CompactSystem`, `PointFamily.row` applies the well-founded subtraction `compactTheta` to the measured linear forms. The assertion on an arbitrary representative is
\[
 {}^c I_M^g(p,[f])=J_M^g(p,f)-
    \sum_{l<g}{}^c I_M^l(p,{}^c\phi_l^g(f)).
\]
The row is unique, kills the prescribed conjugation differences and is compactly supported modulo twisted Levi conjugation for each test class. Multiplication of a test by \(b\circ H_g\) multiplies its value by \(b(H_g(j_g(p)))\). The height uses invariant rational characters, the point integrals the source character and fixed quotient measures.

The finite order of levels and the Levi inclusions are given. `PointLaws` requires generation of the orbital kernel in the direction `Density`, and the matching conjugation identities for the measured values and the compact maps, with the same proper parabolic terms. It also requires the height projections to agree on the embedded points and the compact maps to commute with height cuts on representatives. These are the input identities of II.1.6–7 and VIII.1.4–5. The assertion is conditional on them. It does not construct the parabolic terms or the systems of compact maps.

The last clause assumes the ordinary maps \(\phi_l^g\) into almost compact classes, extended by zero off \(l\le g\), with the corresponding conjugation law. For fixed \(p\), assume the ordinary expansion \(J_M^g(p,f)=\sum_{l\le g} I_l(\phi_l^g(f))\) of II.1.6 including its diagonal. Then
\[
 {}^c I_M^g(p,x)=\sum_{l\le g} I_l({}^c\theta_l^g(x)),
 \qquad {}^c\theta_l=\mathrm{compactTheta}(\phi_l).
\]
This is the point version of the link. Passage to the space of geometric distributions requires the relations among the point distributions to be respected.
