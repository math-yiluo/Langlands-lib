# Reduction of the GL₂ bound to the coordinate integral

`kpQuadraticExceptionalWhittakerUpperBoundAtCover_of_transpose` reduces the
Whittaker rank bound on the image of the long integral to a `finrank` bound
on the range of `kpWhittakerTranspose` for the simple integral in additive
coordinates. This is a fixed-cover reduction for the double cover of GL₂.
It follows the measure comparison in `KPExceptionalWhittakerDimensionProof`
and imposes no tameness condition.

The longest permutation on two letters is the simple swap. For the given
exceptional datum, `kpTameRootCondition_of_exceptional` gives the strict
root norm inequality needed for convergence. In particular this use of the
root condition requires no restriction on the absolute value of two.
`exists_hasKPIntertwiningIntegral_coordinate` supplies an intertwiner for
the coordinate measure, using the same datum and lift as the given integral.
Both intertwiners are nonzero. Regularity of the exceptional character lets
`rank_kpWhittakerFunctionals_intertwinerImage_eq_of_centralCharacter` identify
the Whittaker ranks of the two images.

For the coordinate integral, choose a Haar measure on the lifted unipotent
group, using `kpWhittaker_isMulRightInvariant` for right invariance.
`rank_kpWhittakerFunctionals_intertwinerImage` identifies the desired cardinal
rank with the rank of the transpose. The inducing spaces are finite dimensional
by `finiteDimensional_torusRepresentation`, so the hypothesized bound on
`finrank` gives the asserted cardinal inequality.
