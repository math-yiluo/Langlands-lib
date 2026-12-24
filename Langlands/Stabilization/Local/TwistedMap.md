# The local map on twisted orbital quotients

This is the geometric part of the proposition of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.4.4,
pp. 975–977, in the coordinates of `TwistedRows` and `TwistedSupport`.
Fix a twisted Levi $\tilde M$ in the ambient twisted space $\tilde G$
over a nonarchimedean local field of characteristic zero. The source
data fix the characters and measures. `ComparisonInputs` provides the
ordinary and endoscopic weighted forms $I$ and $I^{\mathcal E}$ of
vol. 1, II.1.6, II.1.12 and II.1.15.

`epsilon C B` applies the linear inverse on the image of regular orbital
evaluation to the row $I^{\mathcal E}-I$ on points strongly regular in
both spaces. The construction uses `Epsilon.epsilon`, including its
choice of extension of the inverse. The statement gives conditions under
which the row belongs to the image and determines the class uniquely.

`TwistedMapStatement` assumes the two support comparisons of
`TwistedSupportStatement`, the local dual criterion on the Levi, and the
germ, patching, evaluation, map, quotient and ordinary Shalika statements.
Both spaces have `Coordinates` with Hausdorff zero-dimensional parameter
spaces. In the particular triplets the ambient parameter must separate
classes at the pinning locus. Under these hypotheses the domain is
exactly `Admissible`. Outside the list it is the full invariant test
quotient. On the list it requires annihilation by all `sourceOver`
distributions over the semisimple classes meeting $\Theta_F$, including
support with nontrivial unipotent parts. Geometric conjugacy describes
those classes in view of the connected centralizers of III.6.2(2).

`LocalData` records the remaining local inputs.

* The common regular locus is dense in the Levi regular locus and its
  parameters belong to the set $E$ used in the expansions. The nonzero
  locus of each regular orbital function is open. These are the density
  and regular orbital properties used for local detection.
* The local test quotients at the Levi parameters are finite dimensional.
  This is the orbital finiteness input for interpolation on p. 976.
* `GermData` at each parameter gives the two expansions of II.2.3 and
  II.2.6 in the form used in VIII.4.4(2)–(3). It includes the lower
  comparisons and agreement of the top germs away from the exceptional
  ambient parameters.

The exterior hypothesis `Epsilon.Away` prescribes a linear comparison
class $\theta f$ agreeing with the difference on common regular points
outside a compact set of Levi parameters depending on $f$. This is the
regular part needed from VIII.4.4(4). These inputs remain hypotheses.

`Epsilon.Realizes` gives the regular identity and uniqueness, agreement
for every compatible extension of evaluation, a linear compact correction
to $\theta$ and a linear choice of almost compact representatives. Each
representative is bi-invariant under a compact open subgroup. In addition,
for every $\delta$ in `sourceGeom M`, the forms $\delta\circ c_a$ have
finite support in the height $a$, where $c_a$ takes the compact component
of an almost compact class. For every admissible $f$ the assertion is

$$
\left(\sum_a \delta\circ c_a\right)(\epsilon_{\tilde M}(f))
   = I^{\mathcal E}(\delta,f)-I(\delta,f).
$$

This is (1) with the intrinsic height pairing. The statement concerns
the almost compact class and leaves cuspidality and the Schwartz
estimates to separate arguments.
