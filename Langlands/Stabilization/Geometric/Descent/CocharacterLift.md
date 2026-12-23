# Lifting rational cocharacters up to a power

Let $q:G\to Q$ be a `CentralQuotient` with induced central kernel $Z$.
The ellipticity test for the rational indicator in Arthur, *A stable trace
formula II. Global descent formulas*, §1, uses the split centre of a connected
centralizer. The following auxiliary facts allow this test to be compared
on the two sides of $q$ using rational cocharacters.

For a closed subtorus $j:T\hookrightarrow Q$, the inverse image
$E=G\times_Q T$ is a torus (`preimage_isTorus`). The projection to $T$
is the base change of an affine fppf quotient. Its kernel is $Z$, still
closed and central by the subgroup preimage lemmas. The result follows
from `centralTorusExtensionStatement`. The commutative group scheme
`preimageTorus` uses this torus structure.

In characteristic zero, `exists_cocharacter_lift` gives, for every
$F$-cocharacter $\nu$ of $Q$, a nonzero integer $m$ and an $F$-cocharacter
$\lambda$ of $G$ such that
$$
q\circ\lambda=\nu\circ [m],\qquad [m](t)=t^m.
$$
Factor $\nu$ through a closed subtorus $T$ by `torusImageClosedTorusStatement`.
The map $E(F)\to T(F)$ is surjective by `inducedTorusQuotientPointSurjectivity`.
Apply `RationalCocharacterLift.exists_cocharacterMapInt_eq_smul` to this map of
tori and the resulting cocharacter of $T$, using $-1\ne 1$ in $F^\times$.
The multiple obtained on the cocharacter lattice is precisely precomposition
with $[m]$. Project the lift from $E$ to $G$.

Finally, `central_of_power` reflects centrality through $[m]$ for any
$m\ne 0$. Indeed, this nonzero character of the split torus $\mathbf G_m$
is faithfully flat by `RelativeRoot.characterFpqc`, so centrality descends
by `IsCentral.of_flat_surjective_precomp`.
