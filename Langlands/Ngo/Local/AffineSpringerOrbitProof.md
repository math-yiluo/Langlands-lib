# The regular orbit through the Kostant section

`affineSpringerOrbit` proves `AffineSpringerOrbitStatement`, the split
form of the regular orbit assertion of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Lemma 3.3.1.

The comparison is chosen first. Given the pinned group, the adjoint
action, the characteristic morphism and the Kostant section,
`SpringerComparison.ofComparison` applies `regularCentralizerComparison`,
the proof of `RegularCentralizerComparisonStatement`, and selects the
homomorphism from the base-changed regular centralizer to the universal
centralizer that this statement provides. The choice is made before the
coefficient field `kv` and the disc parameter `a` are introduced, so one
comparison serves all of them. The second component of `regularOrbit`,
the proof of `RegularOrbitStatement`, gives `SmoothSectionOrbit` for the
regular locus, and `orbitFrameTorsor` proves `OrbitFrameTorsorStatement`.

For each field `kv` and parameter `a`,
`SpringerComparison.regularOrbitIso` is a natural isomorphism from the
underlying functor of the local Picard functor to the regular affine
Springer functor. It is assembled from the regularity of the reference
section, the local frames obtained from the smooth orbit, the stabilizer
property of the comparison at the reference section and
`OrbitFrameTorsorStatement`. `SpringerComparison.regularOrbitIso_mul`
shows that it carries multiplication to the twisting action
`SpringerComparison.regularAction`. Finally
`SpringerComparison.regularAction_transitive` uses, on each test algebra,
the image of the identity as a point of the regular part. Because the
isomorphism is a bijection that carries products to translates, exactly
one element carries any given point to any other.
