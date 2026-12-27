# Geometric distributions on a periodized epsilon class

Arthur, *A stable trace formula III*, §3, Proposition 3.1(a), (3.1),
pp. 29–30, extends the regular identity to singular arguments and
uses descent to obtain cuspidality on pp. 33–34. This vanishing enters
the proof of Lemma 4.3, §4, p. 57. The calculation here transports
geometric values of the ordinary realization through central averaging.
See Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.2.2, pp. 957–958, the averaging formulas after
(1), and VIII.4.4 (1), p. 975, for the geometric evaluation problem.

In an orbital chart with the central translation law, write $T_z$
for `OrbitalTranslation.pullback` on compact orbital classes. It is
induced by $f(g)\mapsto f(zg)$. Its orbital value at $i$ is the
original value at $zi$, which proves that it descends to the quotient.
If $i\mapsto zi$ carries the class filter at $c$ to that at $d$, then
for a distribution $\tau$ supported at $c$, $\tau\circ T_z$ is
supported at $d$. Indeed a class vanishing near $d$ pulls back to one
vanishing near $c$.

For the central average $P_\omega x$ of a class compact on each
height coset, `distribution_orbitalPeriodization` proves integrability
and the formula
$$
 \tau((P_\omega x)_b)
   =\int_Z\omega(z)(\tau\circ T_z)(x_{b+H_{\rm lin}(z)})\,dz
$$
for any linear functional on the compact orbital quotient. Here $b$
is an ordinary height and $H_{\rm lin}$ is the linear part of the
height chart. The left side uses the underlying almost compact class.
The proof pairs the [compact kernel](OrbitalPeriodization.md)
$\mathbf1_{H(g)=b}\omega(z)\phi(zg)$ with $\tau$ in the group
variable, for a representative $\phi$ compact on each height coset.
Translation of heights identifies the slices. Partial integration
commutes with this distribution.

Suppose the class height is locally constant and every central
translation takes the filter at $c$ into a class filter. At the height
of $c$, the translated slice in the integral agrees near $c$, after
pullback, with the slice at the image class height. This is
`OrbitalTranslation.eval_germ_pullback`. With ordinary `Realizes` and
the comparison estimates of [PeriodizedEpsilon](PeriodizedEpsilon.md),
`periodizedEpsilon_geometric` thus replaces the integrand for
$x=\epsilon f$ by
$$
  \omega(z)(I^E-I)(\tau\circ T_z)(f).
$$
It uses the geometric evaluation from `Parameters.exists_evaluation`.
If the two weighted values on these translates agree for every
specified induced distribution and the given test,
`cuspidal_periodizedEpsilon` proves `IsCuspidalOn` for the underlying
almost compact class. The required comparison on translates is an
explicit hypothesis.
