# The right action at one label of the genuine discrete spectrum

Let $B$ be a family of subspaces in the KP automorphic Hilbert space, and let $d$ assign a real label to each subspace. `kpLabelSpace` is the closed sum of the members that are genuine irreducible discrete representations with $d(X)=t$. It is invariant by continuity and invariance of each member. The restricted right action `kpLabelAction` preserves norms and inner products, and continuous orbits remain continuous after restriction.

A selected member embeds by `kpLabelInclusion`. The inclusion intertwines the restricted actions and its adjoint composed with itself is the identity. `kpLabelExtension` extends an operator $T$ on the selected space by zero on the orthogonal complement, by first projecting to this space and then including the output. The resulting operator has genuine discrete image. If $T$ is trace class, the ideal property gives trace class on the whole Hilbert space.

`kpDiscreteTraceWeight_label` treats an orthogonal family of irreducibles. For a selected member $X$ the weight of the extension is the trace of $J^* T J$, where $J$ is its inclusion. The orthogonal projection to the selected space restricts to $J$ on $X$, and the identity follows by testing the compression against vectors of $X$. For a genuine member at any other label, the selected space lies in its orthogonal complement, so the compression is zero.

This realizes the label cut before integrating tests, allowing trace-class estimates on the selected representation alone. The construction uses no particular formula for the real label.
