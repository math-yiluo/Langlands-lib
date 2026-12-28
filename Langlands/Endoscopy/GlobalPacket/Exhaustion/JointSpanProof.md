# Splitting a joint test without changing its finite part

`jointSpan` proves `JointSpanStatement`. Fix an index $i$ and write $U$ for the span of $W_i$. Its image under the continuous trace table map is a subspace of a finite-dimensional complex space, hence closed. The preimage of this closed subspace contains $U$, so it contains $\overline U$.

For $x\in\overline U$, choose $y\in U$ with the same trace table. The image of $y$ under the linear test map belongs to the required span by linearity. The difference $x-y$ is in the closed span and has zero trace table, so its image is one of the allowed generators. This gives the image of $x$ using the same index $i$ for both parts. The assumed algebraic spanning by the images of the closed spans finishes the proof.
