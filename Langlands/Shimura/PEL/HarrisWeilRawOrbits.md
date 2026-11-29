# Raw Harris Weil orbits and geometric paths

The constructions take a supplied positive polarized action `X` over an
admissible CM base `S`, a Harris level `U`, and geometric points of `S`,
that is, points with values in an algebraically closed field. An admissible
CM base is connected, locally Noetherian and quasi-separated, every positive
torsion order is invertible on it, and its schemes of roots of unity are
finite étale at every such order. The frames and their transport use the
relative finite Weil transition statement, the comparison of rational
profinite integers with finite adeles, and the finite étale torsion
statement `TorsionFiniteEtaleStatement`.

`HarrisWeilRawOrbit` at a geometric point `a` is the quotient of the
Weil-compatible adelic frames of `X` at `a` by the right action of the Harris
level `U`, before imposing monodromy invariance. The étale fundamental group
of `S` at `a` acts on it through the monodromy action on frames, which
commutes with the right action. `harrisWeilRawOrbitPath` transports this
quotient along an isomorphism of the fibre functors at two geometric points,
using the equivalence of Weil frames along that path. The composite and
inverse path formulas follow on frame representatives. On a loop the
transport agrees with the monodromy action of that loop.

`harrisWeilRawOrbitRealization` realizes the monodromy action on the raw
orbits at a geometric point `a` by the disjoint union of finite étale orbit
covers of `S`. It applies `DiscreteActionRealization.ofOpenStabilizers`,
which uses that `S` is connected and locally Noetherian and that the point
field is algebraically closed. Openness of the stabilizers is
`weilAdelicFrameOrbit_stabilizer_isOpen`, the continuity of the frame
monodromy in adelic coordinates. That result uses the quasi-separated base,
the rational PEL conditions of the Harris Hodge form, the adelic comparison,
the Weil transition and finite étale torsion statements, invertibility of
the torsion orders, and the finite étale root-of-unity schemes of the
admissible base.
