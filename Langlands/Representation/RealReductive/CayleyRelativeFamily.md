# Real coroot families relative to a split component

Let `S` be a parabolic pair with split part equal to the split part of a
θ-stable Cartan. For a family of real roots, let $D$ be the common kernel of
their restrictions to this split part. `VanishesOnSplitKernel` tests whether
a Cartan form is zero on $D$.

`RelativeCorootFamily` consists of this Cartan, a pairwise strongly orthogonal
family of real roots with real triples, and a compact vector $X$ in the Cartan.
Every root killing both $X$ and $D$ must be one of the listed roots up to sign.
For the $i$th triple, `relativeParitySign` is $-(-1)^{\lfloor N_i/4\rfloor}$,
where $N_i$ counts the elements of `negativeCorootRoots` vanishing on $D$.

This is a relative version of `CorootFamily` derived by the partial Levi
construction. For a coroot coarsening `P`, `vanishes_iff` identifies $D$ with
its split part. Projection onto the Cartan of the identity component of the
zero Levi preserves $X$ under the inclusion. Extending a root along projection
therefore carries a root killing the projected vector to one of the roots
covered by the hypothesis. Restriction recovers the original Levi root.

`innerFamily` assembles the resulting full family. Its rank comes from
`IsCorootCoarsening.cuspidal_and_finrank`. The partial Levi triples give the
same coroot signs under inclusion. The root count in
`ncard_negativeCorootRoots_partialLevi` gives equality of each inner parity
sign with `relativeParitySign`.
