# Relative descent from ambient centralizers

For a relative coroot family of length $m$, let $D$ be the common kernel
in the original split part. `prefixCentralizer j` is the subgroup, viewed as
a set, centralizing $D$ and each coroot with index less than $j$.
`HasConnectedCentralizers` asks for connectedness of these sets for
$0\le j<m$. This includes the centralizer of $D$ when $m>0$ and imposes no
test for the whole family.

`RelativeCorootFamily.hasFineInductionSum` gives a fine sum of length $2^m$
for $m>0$ and an imaginary induction of irreducible discrete series on full
real points. It assumes relative parity, the specified series vector, vanishing
of the exponent on the selected coroots, and `HasConnectedCentralizers`.
In addition either the entire group centralizes $D$ or the complex finrank
of the induction's commutant is at most $2^m$.

The proof chooses a coarsening with split part $D$ by
`exists_corootCoarsening`. The first centralizer is exactly its Levi, so the
projection `zeroLeviPart` gives connectedness of the zero Levi. For any
proper initial segment, the same projection lands in the corresponding inner
centralizer because the discarded split factor fixes every selected coroot.
The projection is onto that centralizer by inclusion of the zero Levi.
Connectedness therefore descends by continuous image, as in
`CorootFamily.tail_hasConnectedCentralizers`. The criterion follows from
`hasFineInductionSum_of_coarsening`.
