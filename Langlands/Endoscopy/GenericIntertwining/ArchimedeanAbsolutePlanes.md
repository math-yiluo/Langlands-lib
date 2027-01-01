# From absolute root homomorphisms to complex charts in every chamber

`ArchimedeanClassical.RootModel.ComplexPlanes` gives a fixed set of
hypotheses for the rank one comparisons in `ComplexChartsAt`. For each
signed absolute coroot $\alpha$ it asks for a continuous homomorphism
from $\mathrm{SL}_2(\mathbb C)$ to the group. It sends the unitary subgroup
into the chosen maximal compact and sends the positive diagonal at $t$
to the exponential of $t$ times the split matrix for $\alpha$. The
unit-circle diagonal reads in the frame as the cocharacter $\alpha$.
For the fixed root bases, the lower parameter $z$ satisfies `ComplexPlane`
on the negative ray space and the upper parameter $-z$ satisfies it on
the positive ray space. The sign agrees with `RootMap.backward`.

`ComplexPlanes.charts` assumes a standard Levi with full split center. It
transfers the comparisons to the source of any lift with representative
one, for bases with the same set of vectors. `absoluteRoot` shows that
the signed direction is a root direction. `raySpace_of_one` and compatibility
of direction transport with negation identify both ray spaces at the
source. `crossing_spaces` then computes the two reverse spaces for the
ratio of the chamber lifts. On these spaces `ComplexPlane.radical` supplies
the two nilradical inclusions, and `ComplexPlane.coordinate` reindexes the
orthonormal bases. The split equivalence fixes the ambient matrices by
`split_eq_ad`, giving the diagonal identity in the new chamber. Compactness
and the circle identity use the original homomorphism unchanged.

This is a reduction of the chamber conditions. Existence of the absolute
homomorphisms and their compatibility with the fixed bases are inputs.
