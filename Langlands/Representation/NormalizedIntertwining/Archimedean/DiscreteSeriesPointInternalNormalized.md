# Regular normalized values on coarse slices of a refinement

`InternalRefinementNormalizedSliceStatement` compares regular normalized
intertwiners for a permutation preserving the coarse blocks of a contiguous
refinement. The normalizing parameter list of each fine block is the list used
in its inner permutation. On a coarse compact slice in the span of the inner
inductions, the value of the fine operator is the tensor of the inner values.
The hypothesis on the fine normalizing numerator is nonvanishing somewhere in
fine parameter space.

The proof combines `internalRefinementUnnormalizedSlice` with
`internalRefinementScalarFactors`. Multiplying the normalization equations and
the continued slice identity gives a scalar equality at each Levi point. The
inner parameters with the fixed outer shifts parametrize all fine parameters.
The unnormalized denominators and the fine normalizing numerator can therefore
be cancelled using density and continuity. At the specified point the
normalized denominators are nonzero, giving the identity of regular values.
This is the normalized form of the slice calculation for exchanges inside an
inducing block in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.8,
printed pp. 637–638.
