# Proof of the Galois square for the norm

`starNorm` proves `StarNormStatement`. Choose a Weyl element from
`CorrectsStar` and lift it using `pinnedWeyl` to a normalizer element $n$
fixed by the pinned twist. This says exactly that $n$ fixes the twisted
origin. Let $r$ be its conjugation on the torus. The pullback of the
chart map $\xi$ on characters is $f$ by `latticeNorm`.

Write $S_P$ and $S_Q$ for the semilinear pinned lifts on the two tori.
The key morphism identity is
$$
 \xi \circ r \circ S_P = S_Q \circ {}^\sigma\xi .
$$
Test it on characters in the image of the target star automorphism,
which runs through the whole lattice. The Weyl correction acts by
pullback along $r^{-1}$. It cancels $r$, and the character formula for
the pinned lifts reduces both sides to the scalar extension of a pullback
along $\xi$.

Base change of sections transports this identity to points. Given $t$,
choose $s$ by applying the semilinear source action and then $r$. The
image $\xi(s)$ is the semilinear target translate of $\xi(t)$. By
`starCorrection` the two semilinear actions are ordinary Galois actions
followed by conjugations by points $v$ and $y$. Thus the source and
target conjugating elements in the square are $nv$ and $y$ respectively.
