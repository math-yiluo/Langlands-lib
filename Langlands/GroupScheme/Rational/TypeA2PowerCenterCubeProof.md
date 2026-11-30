# The centre of a simply connected group with absolute diagram of type A₂^J

`Langlands.GroupScheme.simplyConnectedTypeA2PowerCenterCube` proves
`SimplyConnectedTypeA2PowerCenterCubeStatement.{u}` for groups over an arbitrary
field. Every point of the scheme-theoretic centre over any test scheme has cube
one.

The fundamental centre characters over the separable closure generate the
character group. The two simple-root relations in each A₂ component have
coefficients `(2, −1)` and `(−1, 2)`, with zero coefficients from other
components. Taking twice each relation plus the other shows that three kills
each fundamental centre character, and hence the entire character group.

The centre is represented inside the maximal torus of the given index. Over the
separable closure, that torus is split. Composing three times the centre
inclusion with any torus character gives zero by the character calculation.
Characters separate maps into a split torus, so three times the inclusion is
zero, and faithful scalar extension reflects this equality to the ground field.
Evaluating it at a point of the represented centre and composing with the
maximal torus inclusion gives the asserted cube identity in the ambient group.
