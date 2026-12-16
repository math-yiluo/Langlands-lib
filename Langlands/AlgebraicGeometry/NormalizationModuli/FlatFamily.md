# Flat families of numerator ideals

For a morphism $f:X\to S$, `IsFlatNumeratorIdeal f J I` means that $J$ is an
effective Cartier ideal, $J\subseteq I$, $I^2\subseteq JI$, and both $V(J)$ and
$V(I)$ are flat over $S$. This combines the algebra conditions in
`NormalizationModuli.Blowup` with the flatness conditions for families of
closed subschemes. Even without the quadratic condition or containment,
`flat_product` shows that $V(JI)$ is flat over $S$ if $J$ is Cartier and
$V(J)$ and $V(I)$ are flat over $S$.

Let $\xi:Z\to X$ be bounded with denominator $J$ and numerator $I$.
If $V(I)$ and $X$ are flat over $S$, so is $Z$. If $V(I)$ and $V(J)$
are flat over $S$, then $J\mathcal O_Z$ is a relative effective Cartier ideal.
The proof shrinks the affine charts to lie over affine opens of $S$, using
pushout of section rings and regularity of the Cartier equations to preserve
boundedness. The flatness assertions on such charts follow from the exact
sequences of `NormalizationModuli.FlatAlgebra`.

When both closed subschemes are flat, the two relative Cartier ideals on $X$
and $Z$ stay Cartier under arbitrary changes of $S$. Thus `IsBoundedMap.pullback`
applies. The resulting bounded map has the pulled back numerator. Conversely,
for any bounded map over the new family with the pulled back denominator,
a unique comparison making a pullback square exists exactly when its numerator
is the pulled back ideal. This follows from `IsBoundedMap.existsUnique_pullback`
and the formula for the numerator. Applying base change to the blowup realizing
$I$ proves stability of `IsFlatNumeratorIdeal` under arbitrary parameter change.
