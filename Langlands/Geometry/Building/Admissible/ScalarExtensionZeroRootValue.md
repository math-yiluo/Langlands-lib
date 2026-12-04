# Upper root coordinates of a zero-valued lower root point

`exists_fixed_root_of_zero_value` works with an injective, equivariant scalar extension
map and its affine restriction to an apartment. For a lower root point with value zero,
it finds a nonidentity upper root coordinate of value zero. The upper root restricts
to the lower root or to twice that root. If a subgroup of coefficient automorphisms
fixes the upper torus characters, it fixes the selected coordinate.

The depth-zero calculation uses the intersection of each root group with the reduced
point fixer. Equivariance and injectivity identify the lower fixer with the preimage
of the upper fixer. The restricted upper root group meets the upper fixer in its
depth-zero subgroup. Translating the lower point and its image gives the cutoff at
every real depth, using the ramification factor in the affine apartment map.

The ordered root-group product expresses the extended point uniquely. Its restricted
depth is bounded by the values of the individual coordinates, with each bound scaled
by the positive restriction multiplier. If all coordinate values were positive,
finiteness would give a positive depth for the extended point, contradicting the
cutoff at zero. Coefficient conjugation by an automorphism fixing the characters
preserves each factor and fixes the product, so uniqueness fixes each coordinate.

The ingredients are the root filtrations of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Definition 6.1.2 and Lemma 6.1.6, the reduced apartment realization
of Remark 7.6.5 and the affine scalar extension of §7.9.2.
