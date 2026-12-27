# Exponential descent of the coefficient at the identity

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.6, p. 699, specialize the stable coefficient of VI.5.2
to an untwisted group and the stable class of $1$. They transport it
by the exponential to a distribution supported on the nilpotent cone.
`NonstandardExponentialStatement` describes the resulting functional
on products of Lie algebra tests.

`Ordinary` identifies the pinned group with a quasi-split inner
entry in `GeometricCoefficients.System`, with trivial twists and
cocycle. At each place outside $V$ the origin of the hyperspecial
coset belongs to its subgroup, so the coset is the subgroup itself.
`Ordinary.unipotent` is `System.SA` at the tuple of stable classes
represented by the local identities.

In `Chart`, the local groups are identified with the scalar extensions
of the pinned group. The realization of the group tests in these
coordinates is a linear injection. We use coordinates in which the
reference Haar measure gives mass one to each chosen compact $K_v$
with nonempty interior. Thus `Chart.value` evaluates the coefficient
on a group test $\phi$ with the specified local Haar measures by
multiplying its value in the reference coordinates by
$\prod_{v\in V}dg_v(K_v)$.

The joint graph `ExpGraph` requires convergence of the matrix series
to the indicated group element in every algebraic representation
at every place. The chart requires existence and uniqueness of the
exponential near each nilpotent tuple. For a semisimple group we
use ad-nilpotence to define the cone. `Chart.Extends` requires
\[
  \phi(\exp Y)=\prod_{v\in V} f_v(Y_v)
\]
in a neighborhood of each tuple on that cone.

`Chart.GermConditions` assumes existence of these extensions and
vanishing of the coefficient on group tests whose pullback vanishes
near the cone. Under those hypotheses there is a unique multilinear
form $H$ with $H(f)=\mathrm{value}_{dg}(\phi)$ for every extension.
The statement does not establish the geometric support hypothesis,
stability, or the realization of this form as a tensor.
