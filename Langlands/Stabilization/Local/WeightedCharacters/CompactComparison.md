# Comparison of invariant weighted characters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.2, pp. 1183–1184 and 1186–1188, compare the invariant character at a
height with the Fourier coefficient of the compact variant. The compact
variant uses the compact Levi map. `CompactComparisonStatement` gives the
algebraic comparison on orbital classes and its specialization to a trace.

## Two systems of tests

Fix the inducing Levi $\tilde M$ and use the finite partially ordered set of
Levis above it. Write $A_G$ for the compact tests, $B_G$ for the almost compact
tests and $[f]$ for the relevant orbital class. `Tests` includes the orbital
forms and a Haar frame. In the non-archimedean case the two systems can be
`OrbitalChart.compact` and `OrbitalChart.almost`, with the inclusion of tests
`HeightChart.includeTest`. The argument also allows the compact and almost
compact tests used in the archimedean case.

`CharacterMaps` consists of the inclusion $a_G$ and two families of maps to
orbital quotients. Both use `CompactSystem`, which imposes the diagonal
projection and the zeros outside the order relation. Write $\phi_L^G$ for
the ordinary family on $B$ and ${}^c\phi_L^G$ for the compact family on $A$.
`CharacterMaps.phi` is $\phi_L^G a_G$. At fixed height one can use the
ordinary map after restricting the almost compact test by a cutoff at the
projected height, provided the recursion below holds with this choice.

The two hypotheses on orbital classes are as follows.

* The maps $\theta_L^G$ from compact classes to almost compact classes satisfy
  (2) on p. 1186, including the diagonal case,
  $$
   \theta_L^G([f])=\phi_L^G(a_G f)-\sum_{P<G}\theta_L^P({}^c\phi_P^G(f)).
  $$
  These are the comparison maps of the local stabilization theory of VIII–IX.
  `CompactSystem.CompactThetaStatement` gives the recursion from density and
  the two conjugation laws. The comparison uses the recursion itself.
* For the non-invariant Fourier coefficients $J_G$ on almost compact tests,
  the ordinary invariant characters $I_G$ satisfy the definition on pp. 1183–1184,
  $$
   I_G([b])=J_G(b)-\sum_{P<G} I_P(\phi_P^G(b)).
  $$
  The local trace formula theory supplies the weighted characters on one
  group, the ordinary maps and the factorization through orbital classes.
  No quotient factorization is imposed on $J_G$ itself.

## Conclusions

The rows $\theta_L$ and $I$ agree with the recursions implemented using
`CompactSystem.compactTheta` on linear representatives. The former vanishes
outside $L\le G$ and has value $[a_G f]$ on the diagonal. For the restricted
input $K_G=J_G a_G$, `compactInvariant` agrees with

$$
 {}^cI_G=\sum_{L\le G} I_L\circ\theta_L^G.
$$

This row satisfies the compact recursion (1) with $K$ as input, on **all**
compact tests. In the Fourier comparison $K$ is the coefficient of the
non-invariant spectral family. Moving the integral through the compact
recursion requires integrability, a separate analytic question.

For any trace functional $\tau$ on the almost compact quotient at $M$, take
$J_G=\tau\circ\phi_M^G$. The ordinary invariant row equals $\tau$ at $M$ and
vanishes elsewhere. The compact invariant row for $K_G=\tau\circ\phi_M^G a_G$
is $\tau\circ\theta_M^G$. The latter conclusion uses only the restriction of
$\tau$ to the images of the maps being evaluated. This is the trace calculation
on p. 1188 for imaginary twists when the tempered trace realizes the ordinary
weighted character map on compact inputs. The statement is pointwise and does
not assert meromorphic continuation or existence of the trace input.
