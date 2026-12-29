# The twist on an adapted Levi torus

`Langlands.Endoscopy.MW.AdaptedTwistStatement` gives the compatibility
of pinned twists needed for the standard Levi comparison in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.3.1, pp. 52 and 54–55.

Fix a field $F$, a connected reductive group $G$ with a chart
automorphism $\theta$, and a rational parabolic pair $(P,M)$ with a
rational origin $z$ in its twisted normalizer. Thus the action of
$\operatorname{Int}(z)\theta$ restricts to the given automorphisms of
$P$ and of $M$. Take adapted pinnings for this pair over the algebraic
closure of $F$. Affineness of the two reductive groups is explicit.

The pinned twist of $\theta$ on $G$ and the pinned twist of the
restricted automorphism on $M$ satisfy `AdaptedPinning.Matches`.
They induce equal maps on the full character and cocharacter lattices
of the common torus, and the embedding of the Levi roots intertwines
their permutations. This compares the actions for every such origin.
It does not assert that either twist fixes a particular cocharacter
defining the pair.
