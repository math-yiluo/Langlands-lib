# Regular elements with Cartan centralizer

`RealReductiveGroup.IsStronglyRegular` requires an element of the zero group
to be regular and every element of its zero-group centralizer to fix its
fixed Lie algebra pointwise. Under `IsConnectedRealPoints`, this Lie algebra is
a Cartan subalgebra and the Cartan subgroup equals the centralizer. The Cartan
subgroup contains the original element and is abelian, which gives the reverse
inclusion.

The failure of the centralizer inclusion is the projection of the set of
triples \((g,a,X)\) with \(ag=ga\), \(\operatorname{Ad}(g)X=X\), and
\(\operatorname{Ad}(a)X\ne X\). This set is open in a closed subset of a
locally compact second countable space, so its image is a countable union of
compact sets.

On a Cartan subgroup, the elements commuting with a fixed element outside
the Cartan have Haar measure zero. A commuting set of positive measure would
give a commuting neighbourhood by Steinhaus's theorem. Differentiating along
the one-parameter subgroups of the Cartan and adjoining the central split Lie
directions would then put the element in the Cartan. The centralizer of a
regular element of the Cartan lies in its normalizer. Taking one representative
of each Weyl coset therefore suffices to exclude a larger centralizer almost
everywhere.

The ambient assertion `ae_isStronglyRegular_zeroGroup` uses the finite
Cartan conjugacy theorem in inner type and chooses a \(\theta\)-stable Cartan
in each class. The measure identity `map_cartanConjOrbit_eq_smul` passes
the Cartan almost-everywhere result to each family of regular conjugates.
These families cover the regular locus, which has full Haar measure by
`ae_isRegular_zeroGroup`.
