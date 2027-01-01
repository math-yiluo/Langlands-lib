# Realized signs and the original compact Cartan part

`signSpace` is the image of the compact Cartan signs, viewed as a vector
space over the field of two elements using `AddSubgroup.toZModSubmodule`.
`mem_signSpace_iff` gives the realization criterion in this notation.

For a relative family $F$, `mem_compactSigns_range_iff` identifies the
image of the real root signs on the compact part of the original Cartan.
A binary vector $s$ belongs to the image precisely when some element of
the ambient group fixes the common kernel of the real roots pointwise and
acts on the transformed compact directions $D_i$ by $(-1)^{s_i}$.

`RealizesSigns.exists_compact` gives a representative in the maximal
compact subgroup. The rotations of `RealizesSigns.exists_rotation` preserve
the signs because their exponents belong to the abelian transformed Cartan.
They belong to the maximal compact subgroup because the $D_i$ are
skew under the dagger involution. Each $D_i$ commutes with every other
coroot $H_j$ by strong orthogonality and the bracket formula for $H_j$.
Induction over a finite set of indices thus fixes all the $H_j$ while
keeping the same signs. The resulting representative fixes the original
Cartan pointwise. Indeed, for a Cartan vector $Y$ the difference
$$
Y - \sum_j \tfrac12\operatorname{Re}\alpha_j(Y) H_j
$$
lies in the common kernel by the diagonal coroot pairings. Hence the
representative belongs to the compact Cartan part. The sign vector is
unique by `RealizesSigns.unique`, and the reverse implication follows
from `realizesSigns_compactSigns`.

`noSingleFlip_iff` now tests the absence of single flips by excluding each
coordinate vector from this image. For any coroot coarsening,
`noRealizedSingularReflection_iff_signs` gives the same test for the absence
of realized singular reflections through the specified series vector in
the coarser zero Levi. In one direction every inner single flip is ambient
by `innerFamily_isSingleFlip_iff`. Conversely the representative in the
compact Cartan part belongs to that Levi by
`cartanCompactPart_mem_cartanComponents`, so it realizes the same flip there.
The last equivalence uses `CorootFamily.noRealizedSingularReflection_iff`
on the inner family.
