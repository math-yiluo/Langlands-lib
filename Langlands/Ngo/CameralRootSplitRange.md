# The split root open on an affine chart

These are consequences of the compatibility in `Cameral.RootModel`, the split representation used for Ngô's Lemma 2.4.6. Let $N$ denote the split root model inside a fixed model $M$.

`RootModel.mem_iff_range` transports membership in the root points across the two representing isomorphisms. The equation `incl_app` identifies the subgroup inclusion with composition by the open immersion. Factorization through this immersion is equivalent to containment of the point's entire image in its range.

For an affine test over the split quotient, `chartMap` takes a fixed point over its algebra of sections and precomposes its representing morphism by the canonical isomorphism with the spectrum of global sections. `mem_map_iff` applies the range criterion after restriction to an affine scheme with a single point. Naturality of the fixed model's point isomorphism and of the canonical affine isomorphism identifies the resulting image with the image of that one point under the chart map.
