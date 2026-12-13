# Exponent estimate on a real Cartan chamber

This is the algebraic implication used in the chamber induction of Knapp,
*Representation Theory of Semisimple Groups* (1986), proof of Theorem 12.6,
printed pp. 434–436, as applied in Theorem 12.26(a), printed p. 462.

`IsRealWallChamber` specifies real roots and triples whose half-coroot
normals have nonpositive evaluations at the other walls and for which a
strictly interior direction exists. The closed cone is defined by the weak
root inequalities in the split subspace. `splitCartanInclusion` includes
that subspace into the full real Cartan.

For a seed weight real and nonzero on normalized coroots, assume that
negative coroot evaluations in any Weyl translate imply nonpositive real
parts at the same coroot for the corresponding translate of the target.
`IsRealWallChamber.translation` verifies the hypotheses of
`CartanChamberTranslation` using the real root reflections. To obtain the
required positive direction, first observe that a nonzero target rate
excludes a compact Cartan, since its split subspace would be zero. In the
presence of a compact Cartan in the group, the given noncompact
θ-stable Cartan therefore has a real root. The seed rate is nonzero on
its normal, even if the chosen family of walls is empty. The finite orbit
argument of `CartanOrbitWall` now supplies the direction.

`IsRealWallChamber.nonpos` takes three further hypotheses.

* `HasChamberRayGrowth` bounds the seed exponential sum polynomially along
  each ray of the closed cone, starting at points in a nonempty open set
  in the Cartan which can vary with the ray.
* On each wall the normal derivative `sliceWallDerivative` agrees on a
  nonempty open set with the derivative for a comparison coefficient family.
* Every index supported by that family has nonpositive target rate on the
  corresponding closed face.

Under these assumptions the target rate of each supported seed index is
nonpositive on the entire closed cone. The proof uses injectivity on
restriction to the real Cartan, nonzero seed normal rates and the two-index
fibers of tangential weights from `RealCartanWallAction`, then applies
`translatedCartanRate_nonpos_of_normalDerivatives`. The growth and matching
conditions are hypotheses here.
