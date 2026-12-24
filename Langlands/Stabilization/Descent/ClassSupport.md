# From invariant support and rational lifting to stable support

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.3(1), p. 695, assert that a nonzero stable coefficient
at \(\mathcal O\) has a rational semisimple representative in
\(\mathcal O\) of height zero. `System.ClassSupportStatement` is a
conditional form for the recursion in `GeometricCoefficients`.

In the coordinates of a rational origin, `Input.diagonal` takes a
global twisted semisimple point to each completion through the
principal adele. `Input.coord` identifies a point of the base change
with a point over that completed field. Thus `Projects` compares the
diagonal with an actual member of a set of local points. `HeightZero`
tests the completed logarithmic height of VI.1.1 on every rational
character fixed by the twist. Outside \(V\) the completion uses the
origin of the selected hyperspecial space.

The hypotheses apply at all quasi-split inner entries.

* `GoodLevels` requires compactness in the completed point coordinates
  and membership of the hyperspecial origin in the associated subgroup
  almost everywhere. At places in \(V\) the auxiliary subgroup and
  origin are trivial.
* `InvariantSupport` is the support property used from VI.2.7. Each
  nonzero rational-class coefficient has a rational semisimple point
  projecting into that class and conjugate into the hyperspecial space
  at every place outside \(V\).
* `Term.RationalLifting` asks that a global representative of a
  corresponding lower class give a global representative of the
  ambient stable class. For each invariant ambient character there must
  be an invariant lower character with the norm diagrams of
  `HeightTransfer.Matches`, on the representatives at \(V\) and the
  hyperspecial origins elsewhere. The rational offset is common to all
  places for each pair of characters.

The last condition separates the global lifting problem from local
correspondence. A collection of local diagrams alone supplies local
points. The statement makes no assertion that these can always be
chosen to come from one rational point. None of the hypotheses
requires vanishing of the height.
