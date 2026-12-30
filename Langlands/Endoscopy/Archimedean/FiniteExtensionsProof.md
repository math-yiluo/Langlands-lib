# Finite families over an irreducible constituent

Let $H$ be normal of finite index in $G$ and $\sigma$ an irreducible unitary
representation of $H$. To prove `FiniteExtensionsStatement`, `finiteExtensions`
takes each irreducible unitary $\pi\in Q$ and a nonzero bounded $H$-map
$j\colon\sigma\to\pi$. Form the finite-index Frobenius sum with target
$\pi$. On the identity-coordinate inclusion it gives exactly $j$, because
the inverse of the chosen representative cancels the action inserted by
the inclusion. This gives a nonzero bounded $G$-map from the induced action.
The finite sum and the decomposition below use the action on the Hilbert
space without requiring continuity in the group variable for the induced
action. Thus $H$ need not be open.

Decompose the latter as a finite orthogonal sum of closed irreducible
subspaces. If the Frobenius sum vanished on every summand, its kernel
would contain their supremum, the whole space. On a summand where it is
nonzero, the unitary intertwiner lemma gives an intertwining linear
isometric equivalence with $\pi$.

Keep just the summands realized by members of $Q$ and choose one such member
for each. The range of these choices is finite and lies in $Q$. Composing
the two equivalences through a common summand proves the desired covering
property, including when $Q$ is empty.
