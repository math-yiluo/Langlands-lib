# Scalar intertwining for unitary unramified characters

The theorem `PrincipalSeries.unramifiedUnitaryScalarIntertwining` proves
`PrincipalSeries.UnramifiedUnitaryScalarIntertwining R M RR` for a rational Borel model
`M` and rational root model `RR`. The spanning property follows from
`unramifiedUnitaryCommutingAlgebraSpan`, Harish-Chandra's theorem as used
in Keys (1982), pp. 398–399. The proof uses three other analytic results.

- For a unitary unramified `χ` and `w ∈ W_χ`, `unramifiedNormalizedSelfIntertwinerExistence`
  supplies a normalized self-intertwiner fixing the standard spherical vector
  (Casselman (1980), Theorem 3.1, p. 397 and Keys (1982), p. 398).
- `unramifiedNormalizedSelfIntertwinerProduct` gives multiplication up to a nonzero scalar
  (Keys (1982), p. 398).
- By `unramifiedRankOneScalarTest`, a reflection's normalized operator is scalar exactly when
  `RankOneScalar` holds (Keys (1982), §§2–3, p. 399).

The proof uses `unramifiedRelativeWeylReflections` for faithfulness of the relative Weyl
action, generation by reflections and preservation of root kinds (Borel–Tits (1965), §§5.2–5.3, p. 96).
For an adjoint group, `adjointRelativeRootLattice` gives generation of the integral
functionals by roots and half-roots (Li (1992), Lemma 2.4, p. 752).

## The proof

`RationalRootModel.exists_two_nsmul_eq_root` writes a multipliable root as twice an integral
functional. It pairs the half-root given by `halfRoot_exists` with cocharacters through
`RR.lattice`, using the root field `pairing` and the linearity of `latticePairing`.

For a unitary `χ`, choose by the existence statement a normalized self-intertwiner `A w` for
every `w ∈ χ.stabilizer` (and `0` elsewhere). The choice ensures normalization and fixes the
spherical vector. Apply the spanning statement to `A`. For the product law, use
`stabilizerSubgroup` to see that `w * v ∈ χ.stabilizer` and apply the product theorem to
`A w`, `A v` and `A (w * v)`. The lemma `reflection_mem_stabilizer` gives
`scalarReflections R χ ⊆ χ.stabilizer`. Apply the rank-one test to `A (R.reflection i)`
to finish `SelfIntertwiningStatement`.

For an adjoint group, `RootData.stabilizer_eq_closure_scalarReflections` from
[UnramifiedStabilizerGeneration](UnramifiedStabilizerGeneration.md) gives
`χ.stabilizer = Subgroup.closure (scalarReflections R χ)`. Its hypotheses are the three parts of
`UnramifiedRelativeWeylReflections`, the half-root functionals above, and the adjoint root
lattice.
