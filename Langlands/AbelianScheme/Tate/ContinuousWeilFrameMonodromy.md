# Continuity of Weil-frame monodromy

The setting is that of `WeilAdelicFrame`: an abelian scheme `A` over a
quasi-separated base `S` with its dual-scheme data, a polarization map, the
relative finite Weil transition statement, the comparison of rational
profinite integers with finite adeles, a rational algebra map into the
rationalized endomorphisms of `A`, a rational module `V` with a bilinear form
`ψ`, and a field-valued point `s` of `S`.

## The frame as a homeomorphism

`weilAdelicFrameHomeomorph` takes in addition a finite-dimensional nonzero
rational source `V`, finiteness of the fibre at `s` of every finite étale
cover of `S`, the finite étale torsion statement `TorsionFiniteEtaleStatement`
and invertibility on `S` of every positive torsion order. Under these
hypotheses an actual Weil adelic frame is a homeomorphism from the scalar
extension of `V` to the finite adeles, with its module topology, to the full
rational Tate module of `A` at `s` with its rational Tate topology.

The forward map is continuous by adelic linearity. The source is sigma
compact because a rational basis identifies it with a finite power of the
locally compact, second countable finite adeles. The geometric hypotheses
enter on the target. Finite fibres, finite étale torsion and invertibility of
the torsion orders make the integral Tate module a compact open lattice in
the rational Tate module, so the target is a locally compact Hausdorff
additive group. The open mapping theorem for topological groups gives
continuity of the inverse frame map.

## Coordinate monodromy and stabilizers

`continuous_weilAdelicFrameCoordinateMonodromy` and
`weilAdelicFrameOrbit_stabilizer_isOpen` also take an involution `σ` of the
algebra with `RationalPELConditions σ ψ`, and the hypotheses that the schemes
of roots of unity over `S` are finite and étale at every retained order. The
PEL conditions supply finite dimensionality of `V` and nondegeneracy of `ψ`.
For a general bilinear form these results fail to follow: for the zero form
every unit is a multiplier of the identity operator.

Here `FundamentalGroup s hs` is the automorphism group of the functor of
lifts of `s` to finite étale covers of `S`, and monodromy is its action on
the rational Tate module of `A` at `s`. When `S` is connected and locally
Noetherian and the point field is algebraically closed, this group is the
étale fundamental group of `S` based at the geometric point `s`. The results
of this module hold for every field-valued point and use only the
automorphism group.

Conjugating the monodromy action on the rational Tate module at `s` by the
frame and its inverse makes the forward source operator continuous at each
evaluation. Precomposing with
inversion gives continuity of the inverse operator. Since `V` is nonzero and
`ψ` is nondegenerate, `RationalPELConditions.baseChange_attains_one` gives a
pair in the scalar extension on which the form takes the value one.
Evaluating the form on the images of this pair recovers the multiplier, and
evaluating at inverse monodromy gives the inverse multiplier. These are the
coordinates of the adelic similitude topology, so coordinate monodromy is a
continuous map from `FundamentalGroup s hs` to the adelic similitude points.

At every compact open level the stabilizer of a raw orbit is open. A
representative frame of the orbit identifies the stabilizer with the preimage
of the given compact open level under the coordinate monodromy of that frame.
