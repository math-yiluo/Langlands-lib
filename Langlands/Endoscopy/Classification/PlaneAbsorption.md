# A split plane at the end of a GL list

This internal construction uses `StandardRange` and `Presents` for a non-tempered ambient key $x$. Suppose a presentation $q$ leaves the exceptional `PlanePair` with label $b$ as its residual parameter. The multiset $M$ of GL labels of $q$ with one extra copy of $b$ satisfies

$$\operatorname{blocks}(x)=M+M.$$

Every member of $M$ is fixed by conjugate duality. Consequently the empty multiset is an admissible remainder for `realize_remainder` in `PairedRemainder`.

If every member of $M$ had dimension one, its Arthur dimension would divide one. The temperedness clause of `Presents` would make $x$ tempered. Thus `ordered_labels` can put a label of dimension greater than one in the first position and enumerate the remaining multiset with multiplicities. The first position is adjacent to the residual group. This ordering satisfies the Levi boundary even though $b$ itself has dimension one.

Using `makeLevi` from `LeviCutProof` with the empty remainder gives a positive presentation $p$ with GL multiset $M$. The split family and degree calculation from `TerminalLists` gives $p$ residual group of split degree zero. This proves `absorb_plane`. The predicate `AbsorbsPlane` records the two residual conditions and multiset equality. It makes no assertion about trace transport between the two induced models.
