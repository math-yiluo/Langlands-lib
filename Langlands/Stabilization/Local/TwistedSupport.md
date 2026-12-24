# Semisimple fibres and support of the twisted local map

Use the normalized source tests of simultaneous transfer over a
nonarchimedean local field of characteristic zero. `Twisted.Coordinates`
specifies a continuous invariant parameter $P$ on the rational twisted
space, constant on passage to the semisimple part, with the Jordan
decomposition and finite orbit representatives of
`Endoscopy.GeometricTransfer.SemisimpleSupport`. The representatives
include the unipotent classes in the relevant centralizers. The
logarithmic height on the invariant characters is required to factor
through $P$ by a locally constant map. These are hypotheses on the class
coordinates. The parameter space is Hausdorff and zero-dimensional in
the support statement.

`Coordinates.param` gives the parameters for patching almost compact
classes. If two tests agree on the fibre through a regular point, their
weighted restrictions to its neutral centralizer quotient agree. This
uses invariance of $P$ under twisted conjugation. Their orbital integrals
thus agree with the same character, discriminant and quotient measure.

Let $p$ be the restriction to regular points, and let $O_y$ be the
semisimple elements of $P^{-1}(y)$. `TwistedSupportStatement` identifies
two pairs of subspaces of the dual of the compact invariant quotient.

* `sourceGeom` equals `Weighted.supportedOn` for $p$ over the whole
  parameter space.
* `sourceOver` for $O_y$ equals `Weighted.supportedOn` for $p$ over
  $\{y\}$. The set of points over $O_y$ includes the commuting unipotent
  factors allowed in the Jordan decomposition.

Using `Epsilon.ExceptionalStatement`, the domain `Twisted.tests` therefore
consists of the classes annihilated by every distribution in `sourceOver`
for every exceptional parameter. To interpret these fibres as individual
stable classes meeting $\Theta_F$, one uses the class separation condition
in `TwistedExceptional`.

This is the support translation needed in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.4.4,
pp. 975–977. It combines the geometric distributions of vol. 1, I.5.1,
pp. 119–120, with the local test quotients of II.2.1–2, pp. 259–261.
