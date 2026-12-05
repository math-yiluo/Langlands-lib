# Naturality on cohomology for the canonical Artin comparison

With the identity target functor on the category of modules, the exact
base-change map is the right-derived pullback. The proof identifies
the homology comparison for the identity functor using the inclusions
of cycles and the projections to homology. The formula for the
comparison on an injective resolution gives the corresponding
identity for the right-derived functor.

`cohomologyRestrictToEtaleObject` is ordinary cohomology pullback along
the complex point map of a small étale object, followed by the
coefficient identification with the local-homeomorphism restriction.
The resolution formulas for étale restriction and ordinary pullback
identify both maps with `ExactBaseChange.exactPullbackNatTrans` for the
respective maps of sections. For the étale map the restricted injective
resolution is again injective. For the ordinary map the proof lifts the
pulled-back resolution to an injective resolution.

`cohomologyComparison_restriction_eq` and its component form
`cohomologyComparison_restriction` express naturality of the canonical
Artin comparison in every nonnegative degree along the structure map
of a small étale object of a complex scheme locally of finite type.
The coefficient sheaf is an arbitrary étale module sheaf over a
commutative ring \(R\) in `Type`. The proof applies the functoriality of
exact-source derived pullback to `sectionsComparison_restriction`.
It uses the composition formula for the two paths and the formula for
changing the target coefficient functor by `inverseImageRestrictionIso`.
