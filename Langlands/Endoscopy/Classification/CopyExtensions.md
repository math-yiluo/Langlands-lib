# Full labels over a connected factor of an automorphic copy

This is an application of `ExtensionFibre` to the local input of `LateTensorFactorStatement`. The connected model in `LocalGroup.CopyFactor` is nonzero by irreducibility. Its inclusion into the restriction of `occurrence.label` has a left inverse. Consequently `CopyFactor.above` gives a starting full label for the orbit calculation. No positivity of a character coefficient is required.

For every proof of `LocalGroup.Above π a`, `Above.member` takes the actual model of the connected label $a$ as a `ConnectedMember` of $\pi$. A nonzero intertwiner is injective by irreducibility. `Above.transport` changes the ambient label along an equivalence of restrictions. `Above.reflect` changes the connected label to a conjugate. Given an equivalence $e$ from $b$ to $a\circ c$ and an inclusion $j$ for $a$, the new inclusion is $\pi(\epsilon)je$. Equivariance follows from $x\epsilon=\epsilon c(x)$, and $\epsilon^2=1$ gives nonvanishing.

A `PacketTable.ReflectedPlace` fixes a reflection, index two and regular Haar measure. For a positive-degree key of even orthogonal kind, `of_even` obtains the index from the table. `average` projects a full test onto the identity component and applies the component average. Restricting it back to the subgroup recovers the arithmetic outer average with the original subgroup measure.

For a connected label $a$, `labels` takes the determinant orbit of a witness of containment if one exists, and the empty set otherwise. `mem` identifies membership with `Above`, using `ExtensionFibre.mem_iff`. This makes the set independent of the witness. Given any starting full label above $a$, `sum` gives

$$
\sum_{\pi\in\mathrm{labels}(a)}\Theta_\pi(f)
=2\,\Theta_a(\mathrm{inside}(\mathrm{average}(f))).
$$

The sum is over the finite subtype so it can be used directly in finite products of sums. The formula follows from `ExtensionFibre.trace` and counts a determinant-fixed label once. It holds on arbitrary full tests and does not combine multiplicities of different automorphic copies.
