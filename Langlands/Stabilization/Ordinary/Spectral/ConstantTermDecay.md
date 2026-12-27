# Constant terms and the unitary trace of the central defect

Arthur, *A stable trace formula III*, §3, Proposition 3.1(a), (3.1),
pp. 29–30 and 33–34, uses proper descent to prove cuspidality of the
almost compact class with values $I^E-I$. In §4, proof of Lemma 4.3,
pp. 56–57, this removes the induced terms of the character expansion.
Compare Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.4.4 (1), p. 975, the cuspidality argument on
p. 977 and the Schwartz assertion (6) on p. 978. Here we give a
reduction for central averages following the averaging convention of
VIII.2.2 after (1), pp. 957–958.

## The joint kernel

Write $[g]$ for the compact orbital class of a test on $M$. For the
chosen constant terms $c_j$ let `constantTermTests` be
$$
   X=\{g:\ c_j[g]=0\ \text{for every }j\}.
$$
In particular the pullback of any linear form through one of these
constant terms annihilates $X$. `RegularSeparation` requires that the
lower evaluations $e_i$ satisfying $e_i c_j=e_k$ for an ambient index
$k$ separate the lower compact orbital quotient. This is the form of
separation needed when normalized descent is known on the common
regular set.

`constantTerm_epsilon_component` proves that $c_j$ kills every height
component of the ordinary realization $\epsilon(f)$. Indeed $e_k$ is
then induced from a geometric evaluation, so `inducedSpan_le_ker`
gives $I^E(e_k)=I(e_k)$ under the proper descent hypotheses. Geometric
evaluation in `Realizes` agrees with ordinary evaluation at $k$.
This handles even those $k$ outside the initial regular set $V$.
Taking a component just multiplies the resulting zero by the indicator
of the chosen height. Now apply regular separation.

## Passing to the central class

Assume $X$ is invariant under left translation by the full centre.
For any class $x$ compact over each coset of the central height group,
write $x_a$ for its compact component at $a$. Suppose $c_jx_a=0$ for
all $j,a$. Pair the component of the periodization at $b$ with
$\tau=e_i c_j$ for any lower evaluation. By
`distribution_orbitalPeriodization` the value is
$$
  \int_Z \omega(z)\,\tau\bigl(T_z x_{b+H(z)}\bigr)\,dz,
  \qquad T_z[g]=[g(z\,\cdot)].
$$
Each compact representative of $x_{b+H(z)}$ belongs to $X$. So does
its left translate by $z^{-1}$, and the integrand vanishes. Separation
by all lower evaluations proves `constantTerm_periodization`.

## Consequence for a representation trace

Under the section, translation and weighted slice hypotheses of
[CentralEpsilonDescent](CentralEpsilonDescent.md), suppose a central
test $\varphi$ in the almost compact space realizes the prescribed
central weighted defect on $V$ for an input with exceptional vanishing.
Use `centralEpsilonDescent_iff` to identify its orbital class with
the periodization of the ordinary realization at the chosen lift.
The preceding results put every slice of $\varphi$ in $X$.

For an admissible irreducible unitarizable representation acting by
$\omega$ on $Z$, assume the central power condition on heights and
an expansion by `twistedForms` modulo $X^\perp$. The latter is just
an expansion on the tests in $X$. `rapid_of_properDescent` applies
[CuspidalExpansion](CuspidalExpansion.md) and the matching form bound
`rapid_centralEpsilonDescent`. For a section $s$ of the height lattice
modulo the heights of $Z$ it gives rapid decay of the distribution
character on the slices $\varphi_{s(a)}$ in the quotient norm.

This deduction requires the ordinary realization and periodizability
of the comparison classes, including their matching form estimates.
It supplies neither those analytic inputs nor the classification
giving the expansion on $X$.
