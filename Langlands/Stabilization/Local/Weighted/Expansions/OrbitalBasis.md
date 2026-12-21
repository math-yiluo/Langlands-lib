# Orbital coordinates over a semisimple class

`OrbitalBasisStatement` supplies the linear algebra for the reduction to
orbital integrals in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.3.2, printed pp. 279–282, especially the start
of the existence proof on p. 281 and formula (5) on p. 282. It is a
derived assertion in the setting of `OrbitalGerm.OrbitalSpace`.

Fix the test quotient $A.Q$ and a semisimple parameter $c$. The space
`geometricAt A (classFilter p c)` consists of functionals annihilating
tests whose regular orbital evaluations vanish near $c$. Choose points
$x_i$ in this fibre from distinct orbits. The list must meet every orbit
at whose stabilizer $\omega$ takes only positive rational values, the
necessary condition in `TwistedSpanning`. For unitary $\omega$ this means
the stabilizer character is trivial. Require triviality on the
stabilizers of the chosen representatives.

Provide quotient measures and nonzero scales as in `OrbitMeasure`. Assume
the integrals converge and vanish on the kernel of the test quotient map.
Then there is a unique basis $B$ of the indicated geometric distribution
space whose values on tests are
$$
   B_i(P.\mathrm{test}(f)) =
     s_i\int_{Z_i\backslash M_i} f(g^{-1}x_i)\,\omega(g)\,d\nu_i(g).
$$
Here $g$ acts via the given isomorphism with the acting group, and the
integrand uses the quotient representatives of `OrbitMeasure.integrand`.
The nonzero scalar $s_i$ retains the chosen normalization of the orbital
integral, including any discriminant factor. Measures are fixed throughout.
The assertion does not construct the test quotient or prove convergence
for a particular group.
