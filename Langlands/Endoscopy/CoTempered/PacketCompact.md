# Compact realization at the marked packet occurrence

`PacketSeries.PacketCompact` assembles the two columns of the diagram
of AGIKMS, Theorem 6.5.1, Step 1 (pp. 114–115). The datum is relative
to a refinement of the sorted induction, an endoscopic parameter for
the GL block and a marked packet key.

The maximal induction uses the parabolic, lift and operator of an
`IsBlockModel` witness. Its inducing class is the support of the
marked occurrence. `Parameters` supplies the half modulus, compact
decomposition and twists. The two long operators on the exponent line
are given by the inner maps of `Columns`. They use the same standard GL
projection and residual quotient. The other inputs are the upper
series, the maximal family with its values on the compact subgroup at
zero, and Levi charts together with the factorization of the transported
sorted map.

`atMark` applies the block comparison to the mark and the identification
of its paired map. For any resulting binary equivalence, `refined`
constructs a `RefinedCompact`. Its Weyl diagram is the one from
`Columns.images`. The representative on the maximal row is literally
the one from the packet model. The comparison at the top follows from
the definition of the transported operator. At the bottom,
`Series.normalized_of_compact` promotes the prescribed compact values to
equality of maps. The binary equivalence and its intertwining property
give the two remaining packet identifications. `slices` uses the same
two quotients and middle equivalence, so no identification of a second
choice of factorization is needed.

This construction concerns the coordinates of the arrows. The analytic
continuation, Weyl products, Jacquet selection and the endoscopic
reflection identity require their own hypotheses.
