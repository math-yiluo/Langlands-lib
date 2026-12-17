# Interpolating inside the neutral fibre

`positiveImage` proves `PositiveImageStatement` by joining any two points of the neutral fibre in a family over an integral affine scheme. Throughout, $K$ is algebraically closed and the geometric topology on the source Grassmannian comes from the given ind-scheme presentation.

## Meeting two opens in one family

Let $B$ be a finite type integral $K$-algebra and $z\in F(B)$. By exhaustivity, $z$ comes from a morphism $\operatorname{Spec} B\to X_n$ to one stage of the presentation. For an open $U\subseteq F(K)$, the final topology gives an open of $X_n$ cutting out the preimage of $U$ on rational points. Pull this open back to $\operatorname{Spec} B$. Naturality identifies its rational points with precisely the specializations of the parameter for which $z$ takes values in $U$.

If two opens are each met by specializations of $z$, their pullbacks intersect by irreducibility of $\operatorname{Spec} B$. The intersection contains a closed point since the scheme is Jacobson. This point is rational and gives a map $B\to K$ specializing $z$ into both opens. This proves `IndSchemePresentation.family_inter`.

## Applying the family argument

Take two opens meeting the neutral fibre and choose a point of the fibre in each. By `fieldCosetComparison` each point is represented by a loop on $J$. Compatibility of $p$ with loops and the coset criterion `ofLoop_rel_iff` say that the images of these loops in $N$ are restrictions of positive loops.

Connectedness of the closed fibre of $N$ lets `positiveInterpolation` join the two positive loops over a finite type domain $B$. Restrict the family to the punctured disc. The generic isomorphism gives a bijection on loops over $B$ by `bijective_loops`, so the family lifts uniquely to a loop on $J$ and hence gives a family of framed torsor classes.

Naturality of restriction and change of group shows that every $K$-specialization maps to the class of a positive loop on $N$, hence to the trivial class. Injectivity on loops over $K$ recovers the two original representatives at the prescribed parameters. Applying `family_inter` now gives a point of the neutral fibre in both opens, proving preirreducibility.
