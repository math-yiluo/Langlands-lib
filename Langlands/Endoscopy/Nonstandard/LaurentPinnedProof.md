# Pinned description and extension over the Laurent disc

`laurentPinned` proves `LaurentPinnedStatement`. This supplies the
geometric input to the comparison of stable orbital integrals at the
full Levi. The construction is independent of Haar measures.

The numerical hypothesis `GroupGoodAt` excludes divisibility of the Weyl
order by the specified prime. Apply `laurentModel` with the given torsor
and frame. Its full Levi is the ambient group with the identity
inclusion, up to the stated equality. The resulting `PinnedFrame` gives
the split pinning, its lifted action, the model isomorphism and the
identifications of the torus and characters.

The base of the pinning has the same Coxeter bound as the given base by
`coxeterBound_map`. Chevalley restriction and the Kostant section over
the coefficient field give the split maps. `pinnedPairOfLift` descends
them in the prescribed twist. The differential of the model isomorphism
transports the characteristic to the chosen integral Lie scheme. All
these choices are made for the whole family.

For an ordinary chart, postcompose its conjugacy equation with the Levi
inclusion. The differential commutes with extension of coefficients and
the adjoint action. The chart's equation for the toral coordinates,
evaluated on the inverse image of a character under the parameter
restriction, gives precisely the required character differential.
`LaurentFrame.characteristic` now identifies the characteristic on the
geometric generic fibre with the twisted Weyl quotient of $X$.

The equality of orbits in the restricted datum implies the original
orbit equality by `ParameterRestriction.orbit_eq_iff` and `map_rep`.
Consequently `laurentExtension` extends the generic characteristic to
the disc and proves regularity on the generic fibre. For any of the
specified cameral tori, stabilizer identifications and finiteness proofs,
`LieSection.ofTangent` uses exactly the original model and Lie section.
This gives the parameter equation of `PinnedOrbit` by definition, and
the descent equation follows by cancellation of the differential with
its inverse.
