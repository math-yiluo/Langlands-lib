# The ordinary cuspidal map at fixed central character

Arthur, *A stable trace formula III*, Proposition 3.1(a), pp. 28–29,
and Corollary 3.2, p. 38, give the ordinary map (3.1) and its compact
correction (3.8). `ordinary_formula` constructs the map and both weighted
terms in the local setting of `LocalSourceConstruction`. The domain
`G.zeroTests T` imposes the parabolic unipotent conditions at every
height. The codomain uses the almost compact orbital quotient for the
specified central character, with cuspidality tested along the Levi
family of the descent data `D`. To test all proper Levi subgroups one
uses a family covering them.

`OrdinaryIntegrals` specifies the invariant and endoscopic terms by
pullback to the full geometric distributions of the underlying Levi.
The pullbacks are the height sums `G.projected` of the respective
weighted integrals on slices of the test function. The arguments after
projection are the image `C.characterGeom H.ordinary`. In particular,
no preferred lift of these arguments enters the definition. Surjectivity
onto the image gives `OrdinaryIntegrals.unique`.

The inputs include the prior comparisons and developments, the local
limit and paired expansions with descent or central alternatives, and
the compact modification with the displayed identifications of its
uncorrected rows. The central lift is surjective and the modified rows
have the translation and support data of `CompactRow`. There is also a
translation hypothesis on the leading and lower terms of the invariant
recursion. All these inputs are hypotheses of the construction.

Using the section `selectedHeight_section`, `ordinary_construction`
provides a cuspidal map, a compact linear lift and their `Realizes`
identities, including the singular evaluations. Translation makes the
invariant term descend. Adding it back to the descended difference
shows in `Realizes.endoscopic_ker` that the endoscopic term also descends.
The two quotient maps `characterIntegral` therefore give the pair and
`Realizes.ordinary_character` proves (3.1) on the entire image.

`evaluates_iff` tests this equation on any basis by linearity in the
distribution. Separation of orbital classes by that image then gives
`Evaluates.unique`, even without specifying the compact lift.
`Evaluates.corrected_iff` applies the same separation to (3.8). On
compact inputs the extended distribution acts by ordinary evaluation,
and linearity splits the correction into the endoscopic term minus the
invariant term. Thus the character identity is equivalent to the
identity in the orbital quotient. Uniqueness of a compact test
representing that quotient class is not asserted.
