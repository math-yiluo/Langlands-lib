# Truncation lattices in the coordinates of induced rows

The relative space at a Levi $L$ is the intersection of the bottom flat with the orthogonal complement of the flat at $L$. Three maps identify the spaces needed to count points in an induced row.

* `InvariantCut.relativeIsometry` takes the relative space formed inside the fixed ambient space to the relative space in the original coordinates. It uses the isometry onto the image under inclusion. The image of each internal flat is the corresponding original flat by `map_inside`. The image of the intersection with the orthogonal complement is obtained by `mapSub_inf_orthogonal`.
* `InducedBlocks.topIsometry` applies this inclusion to the top of an admitted induced row for the trivial induction datum. The induced bottom flat agrees with the original one by the description of the base roots. The induced top flat agrees with the flat at $L$ by `flat_liftCut` and `liftCut_top` in `InducedCutEquiv`.
* `PairedCut.secondIsometry` continues the second row's isometry to the first relative space, using `flat₂` at the bottom and at $L$. The order isomorphism preserves the bottom. Thus both sides use the coordinates of `PairedCut.latticeFrame`, the realization of the first center presentation in `PairedRealization` for the full interval.

For a realization $R$ and an isometry $f$ from a row space to the relative space, `Realization.inRow` pulls back the lattice `inFace` along $f$. The inverse isometry sends a lattice basis to a lattice basis, and the covolume stays unchanged by measure preservation and the covolume formula for a preimage lattice. In particular, take $K\subseteq A$ commensurable with the relation lattice at $L$, with $A$ finitely generated. By `PairedCovolumes` the pullback of $A$ has a lattice basis. For every complex $c$, `inRow_scale` gives
$$
\frac{c\,\operatorname{covol}(R.\mathrm{inFace}(L,K))}
     {\operatorname{covol}(R.\mathrm{inRow}(L,f,A))}=c[A:K].
$$
This places the index calculation in the same coordinates as the truncation on the measured block.
