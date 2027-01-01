# Fine root directions crossed at one outer wall

For a Weyl lift $a$ from the reference pair $S$ to $P$ and an inner pair $A$
in the zero Levi of $P$, `WeylLift.projectDirection` restricts a covector of
$P$ refined by $A$ to the outer split part, pulls it back to the split part
of $S$, and normalizes it on the regular element of $S$. The projection of
a purely inner covector is zero.

Suppose the positive directions of a second lift $b$ are obtained by
crossing one positive direction $\delta$ of $a$. Then
`mem_refinedDirections_cross` identifies the directions in the refined
inversion integral of the ratio of $a$ and $b$ with the fibre over $\delta$
among all refined root directions.

This follows from the definitions of `refinedDirections` and `rootRay`.
Normalization of the fine root multiplies it by a positive scalar, which
cancels when the projection is normalized. An outer inversion must be
positive for $a$ and negative for $b$, hence project onto the unique crossed
direction. Conversely, a root projecting onto $\delta$ has strictly positive
outer evaluation. The lexicographic order makes it a positive refined root,
and `positiveRoot_refinement_cases` gives a positive outer root. Its target
evaluation is negative since $-\delta$ belongs to the chamber of $b$.
