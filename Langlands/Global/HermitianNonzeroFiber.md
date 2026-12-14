# Nonzero finite Hermitian fibers

Let $B$ be a finite-dimensional simple rational algebra in which every
nonzero element is invertible, with involution $σ$ of the second kind.
For any symmetric rational coefficient $a$ and basis $c$ of symmetric
elements, `hasPositiveBoxBound_finiteLevelTuple` gives the local lower bound
of `PositiveFiberBound` for the finite level tuple map, with arbitrary
additive Haar measures on the source and target.

`lastVariableTuple` groups the first two coordinates as parameters for
the final coordinate. Writing a frame as $(x,y,z)$, replacing $z$ by $t+z$ adds precisely
`finitePlaneLinear σ c y t` to its tuple. By `ae_finitePlaneLinear_section`
this linear map has a linear right inverse for almost every $y$. The right
inverse is continuous for the module topologies. Pulling this assertion
back to $(x,y)$ gives the translation lifts required by
`hasPositiveBoxBound_of_translations`. Reassociation of the product and
uniqueness of additive Haar measure up to positive scaling transfer the
bound to the given frame measure.

`IsNormalizedFrameFamily.ne_zero` applies `HasPositiveBoxBound.ne_zero` to
the continuous fiber density from the normalization. Thus every rational
level, including zero, has nonzero finite-adelic fiber measure.

With Haar measures in the real chart, `IsNormalizedFrameFamily.adelic_ne_zero`
gives the same conclusion for the adelic product. The pushforward through
the continuous chart preserves nonvanishing, and the total mass of a product
is the product of the total masses.
