# A rank-one reference for integral-slope order slices

`cyclicRankOneSliceReference` supplies the ordinary rank-one compact germ expansion and
the two nonzero reference values used in `cyclicFullOrderSlice`. For a $p$-adic field $K$,
a uniformizer $\pi$, a Haar measure giving the standard maximal compact of
$\mathrm{GL}_1(K)$ mass one, and any $k\in\mathbb N$, the two reference integrals can
both be taken equal to one.

The construction takes $a=\pi^k$, scaling unit $c=a^{-1}$ and $\gamma=aI_1$. Its
characteristic polynomial is linear and separable, and rescaling gives slope zero.
Every element centralizes $\gamma$. The proof pushes the group measure to this
centralizer by the canonical isomorphism and uses `isCompatible_dirac_of_forall_mem`
to give the one-point quotient mass one. Right invariance of the group measure follows
from commutativity in rank one. Applying `cyclicOrdinaryCompactGermAtRank` gives the
ordinary expansion.

Integration against the quotient point mass evaluates each test at $\gamma$.
`cyclicFullShape_J0` identifies the parahoric of the single block with the standard
maximal compact by checking the valuation conditions on the matrix and its inverse.
`cyclicFullShape_rotation` identifies rotation through $k$ full turns with $\pi^k I$
by `iwahoriRotation_pow_card_eq_scalar`. Both identities hold in arbitrary positive
rank. In rank one the rotation coset thus contains $\gamma$ and its index factor is
one. The scalar also lies in the maximal order and its determinant equals $a$, so
the normalized order slice has the same value.
