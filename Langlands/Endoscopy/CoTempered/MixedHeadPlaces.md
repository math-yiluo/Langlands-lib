# Occurrences in the mixed and diagonal extensions

`MixedHeadPlacesStatement` isolates the component calculation behind the two extensions of the tempered remainder in the proof of AGIKMS Lemma 7.6.1. A parameter $Y$ has the blocks of $X$ and a finite family $S$ of new good blocks. When the two groups have the same good-type test, `MixedHead.Places` can identify the good occurrences of $Y$ with those of $X$ and the indices of $S$, preserving the block at each occurrence. This works with repeated blocks and retains both halves of the other-type part in the total multiset.

For every such identification `erase` restricts a component vector to the old occurrences. It sends their basis vectors to the corresponding basis vectors of $X$ and kills every new basis vector. If the old good blocks have Arthur length one and the new ones have even Arthur length, the Arthur element of $Y$ is the sum of the new basis vectors.

For a vector with common coordinate $a$ on the new occurrences, its determinant in additive notation is the old determinant plus $a$ times the total dimension of $S$ modulo two. The new multiset goes entirely into the positive part if $a=0$ and otherwise entirely into the negative part. The other part is unchanged. These are calculations of the two multisets before twisting the endoscopic factors.
