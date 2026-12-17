# Proof of separatedness for smooth groups with geometrically connected fibres

`smoothConnectedSeparated` proves `SmoothConnectedSeparatedStatement` in all
universes. Let `G` be a smooth group scheme with geometrically connected
fibres over a scheme `S`.

For an open immersion `i` from `P` into `G` over `S`, consider the map
\(d:P\times_S P\to G\) taking \((u,v)\) to \(i(u)i(v)^{-1}\).
`division_square` generalizes the pullback argument in
`Langlands.GroupScheme.FieldSeparatedProof` to a monomorphism. On all test
objects the equation \(d(u,v)=1\) means \(i(u)=i(v)\), hence \(u=v\).
Thus the pullback of the unit along `d` is the diagonal of `P` over `S`.
`division_open` factors `d` through the product of the inclusion and its
composite with inversion, followed by the smooth multiplication of `G`.
This makes `d` an open map.

For any point `x` of `G`, choose an affine open `P` containing the unit over
the image of `x`. The intersection of `P` with its inverse still contains
that unit. `RelativeIdentityComponent.fiberι_mem_range_product` and
connectedness of the residue fibre place `x` in the multiplication image of
two copies of this intersection. `product_subset` factors this multiplication
through `d` by inverting the second input, so `x` lies in the image of `d`.

The diagonal of `P` is closed since `P` is affine. The pullback formula for
ranges therefore makes the preimage of the unit image under `d` closed.
If `x` lies outside the unit image, the open image by `d` of the complement
of this preimage gives an open neighbourhood of `x` disjoint from the unit
image. This proves `closed_unit`.

The unit is an immersion by `unit_isImmersion`, so its closed image makes it
a closed immersion. Applying `diagonal_isPullback_unit` on the whole group
gives a closed diagonal and hence separatedness. No global choice of an
affine open containing the entire unit section is required.
