# Haar probability and character integrals on the real height torus

`spectralMeasure` proves `SpectralMeasureStatement` in
`Langlands.Stabilization.Local.Spectral`. Let $V$ be a real vector space
and $\Lambda$ an additive subgroup. The hypothesis `FullLattice Λ` supplies
a finite real basis of $V$ whose integer span is $\Lambda$. For the real dual
$V^*$ with the topology of pointwise convergence, put
$$
  \Lambda^\vee=\{\mu\in V^* \mid \mu(\Lambda)\subseteq 2\pi\mathbb Z\},
  \qquad T=V^*/\Lambda^\vee.
$$
Then `RealTorus Λ` is the compact Hausdorff group $T$ with its quotient
topology. Its Borel sets carry a unique additive Haar probability measure.
For every such measure $\sigma$ and every $x\in\Lambda$ the theorem gives
$$
  \chi_x([\mu])=e^{i\mu(x)},\qquad
  \int_T\chi_x(t)\,d\sigma(t)=
    \begin{cases}1&x=0,\\0&x\ne0.\end{cases}
$$

## Periods and normalization in the source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.2, first paragraph on printed p. 936 (PDF p. 376), defines
these periods for $V=\mathcal A_{\widetilde M}$ and
$\Lambda=\mathcal A_{\widetilde M,F}$ and gives the compact quotient
measure of total mass one. The character integral above follows from
that convention. In VIII.1.3, printed pp. 938–939 (PDF pp. 378–379),
the integral just before (1) and the formula (1) itself use a translate
of the imaginary torus for $\widetilde R$. After choosing a lattice origin,
the dependence of the exponential factor on the imaginary direction is
given by $e^{-(\nu+i\mu)(x)}=e^{-\nu(x)}\chi_{-x}([\mu])$.
The Lean character `phase x` uses the positive sign.

The source is `moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## A compact box mapping onto the quotient

Evaluation at a fixed vector is continuous by the definition of the dual
topology. In `periods_closed` the period subgroup is the intersection over
$x\in\Lambda$ of the inverse images of the closed subset
$\mathbb Z\subset\mathbb R$ under $\mu\mapsto\mu(x)/(2\pi)$. The quotient
by this closed subgroup is Hausdorff.

For the basis $b$ supplied by `FullLattice`, let $L_a$ be the linear form
with values $a_j$ on $b_j$. The map $a\mapsto L_a$ is continuous since
evaluation at each vector is a finite linear combination of the coordinates
of $a$. In `FullLattice.compact` the map $a\mapsto[L_a]$ sends the compact
box $[0,2\pi]^n$ onto $T$. Indeed, given a form $\mu$, take
$$
  a_j=2\pi\left\{\frac{\mu(b_j)}{2\pi}\right\},
$$
where braces denote fractional part. On each basis vector $\mu-L_a$ takes
an integral multiple of $2\pi$ as its value. Induction on the integer span
extends this to all of $\Lambda$, so $[L_a]=[\mu]$. This also works for
rank zero, when the box is a singleton.

The entire quotient is now compact with nonempty interior. Taking it as
the normalizing set for `Measure.addHaarMeasure` gives mass one by
`Measure.addHaarMeasure_self`. Uniqueness is Mathlib's
`Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure`.

## Character orthogonality

`phase_mk` compares the representative chosen by `phase` with any lift
$\mu$. Their difference evaluates at $x$ to $2\pi n$ for some integer $n$,
so both give the same exponential. Continuity follows by the quotient map
property in `phase_continuous`, and the exponential addition law gives
$\chi_x(s+t)=\chi_x(s)\chi_x(t)$ in `phase_add`.

In `integral_phase`, $\chi_0$ is constant one, so its integral is the total
mass. For $x\ne0$ choose a nonzero basis coordinate $x_j$ and scale the
corresponding coordinate form by $\pi/x_j$. Its class $u$ satisfies
$\chi_x(u)=-1$. Translation by $u$ preserves the integral and negates the
integrand, forcing the integral to vanish.
