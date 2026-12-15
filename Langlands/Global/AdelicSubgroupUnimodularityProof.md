# Restriction and approximation for the modular character

`adelicSubgroupUnimodularity` proves `AdelicSubgroupUnimodularity` by determining the modular character on the embedded factors.

For a closed normal subgroup $N$ of an ambient group and a subgroup $C$, the intersection $N\cap C$ is closed and normal in $C$. If an isomorphism onto $N$ identifies a unimodular subgroup $D$ with this intersection, `modularCharacter_subgroupEquiv` implies that every image of a point of $D$ belongs to the kernel of the modular character of $C$. The proof uses the image $K$ of this kernel in the ambient group. This image is closed by continuity of the modular character and closedness of $C$.

For finite places take $N$ to be the range of `ofPlace`. For the joint infinite factor take the kernel of the finite projection, identified with the infinite group by `ofInfinite` and `infinite`. The assumed membership criterion identifies both kinds of intersections. In particular, given $x\in C$, the insertion $a$ of its infinite part and the insertions of each individual finite component belong to $K$.

The point $xa^{-1}$ has trivial infinite part. Induction using `truncate_insert` puts every finite truncation of it in $K$. By `tendsto_truncate` and closedness, $xa^{-1}\in K$, whence $x\in K$.

The module also gives `AdelicGroupPoints.ext_infinite_finitePlace` and `AdelicGroupPoints.atPlace_inr_ofInfinite` for calculations retaining the joint infinite factor.
