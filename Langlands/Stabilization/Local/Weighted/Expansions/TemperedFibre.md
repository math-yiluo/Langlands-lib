# Temperedness on the inner fibre

`TemperedFibreStatement` gives the analytic comparison for the tempered assertion of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.4, p. 328 following (2), and the corresponding square-integrability comparison relevant to the inducing representations on pp. 329–332.

Use a `TwistExtension` satisfying `Untwists`, with \(G,H\) second countable locally compact Hausdorff groups. Assume that \(D/q(Z(H))\) is finite and that \(\theta\) fixes \(Z(G)\) pointwise. Give the two quotients by the centre their Borel structures and independently chosen Haar measures. Let \(\rho\) on \(H\) have a smooth unitary central character \(c\). Assume both \(\rho\) and \(\pi=\rho\circ i\) are admissible.

The smooth duals coincide as subspaces of the same algebraic dual. There exists a smooth unitary central character \(d\) for \(\pi\) such that for every extended nonnegative exponent \(p\) the following conditions are equivalent.

* All absolute matrix coefficients of \(\rho\) against smooth dual vectors descend via \(c\) to functions in \(L^p(H/Z(H))\).
* All absolute matrix coefficients of \(\pi\) against smooth dual vectors descend via \(d\) to functions in \(L^p(G/Z(G))\).

Consequently `IsTemperedModCenter` is equivalent for the two actions, and so is `IsSquareIntegrableModCenter`. The equivalence concerns each representation and its entire restriction. It does not require irreducibility or a choice of constituents.
