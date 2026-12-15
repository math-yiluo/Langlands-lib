# Construction of the two stages of cuspidal induction

For a parabolic pair $P$, an exponent $\nu$ and a coefficient representation $\delta$, `P.cuspidalStages ν δ` constructs an element of `CuspidalInductionStages P δ ν`. This internal construction realizes the negative real exponent convention of `RefinedStandardInductionStatement`. The construction itself needs no cuspidality condition on the coefficient.

The operation `coarseningAt` extends the point construction of `ChamberPointParabolic` to any split component. For $H\in\mathfrak a_P$, take those elements of $\mathfrak a_P$ commuting with every element centralizing $H$. This is the dagger-fixed centre of the centralizer of $H$, since any element of that centre commutes in particular with the centralizer of $\mathfrak a_P$. Use $H$ as the regular element of the resulting pair.

For `negRealParabolic`, take $H$ trace dual to $-\operatorname{Re}\nu$. Write $B$ for this pair. Its nilradical is the sum of the positive eigenspaces of $\operatorname{ad} H$. Expanding in root spaces for $P$ and using symmetry of the trace form identifies the contributing roots with those on whose trace duals $\nu$ has negative real part. The same trace identity for the roots of $B$ gives the strict negative chamber condition on the restriction to $\mathfrak a_B$.

Inside the full Levi of $B$, use the split part and regular element of $P$. The inner exponent evaluates $\nu$ after subtracting the trace projection onto $\mathfrak a_B$. The remainder belongs to the zero Levi Lie algebra, hence is trace orthogonal to $H$. This proves that the inner exponent is imaginary. The projection also gives the direct sum decomposition of $\mathfrak a_P$ and the two required restriction identities.

Refine $B$ by the slice of the inner pair to obtain the full pair. The split and nilradical identities follow from `FullLeviParabolic` and the refinement product formula. Identifying the inner and full zero Levis with that of $P$ on underlying group elements transports the coefficient, with identity isometries on its Hilbert space.
