# Conjugacy on rational points of maximal tori

`Langlands.GroupScheme.maximalTorusPointsConjugacy` proves
`MaximalTorusPointsConjugacyStatement`. It specializes geometric conjugacy
of maximal tori to rational points, as in Milne, *Algebraic Groups*,
Theorem 17.10, applied inside the identity component.

Let $j:S\to G$ and $j':S'\to G$ be the given maximal tori.
`exists_isMaximalTorus_identityComponent` factors $j$ through $G^\circ$,
so its image on points lies in $G^\circ(k)$. Applying
`maximalTorusConjugacy_in_identity` in the order $j',j$ gives a point $g$
whose image lies in the identity component, and an isomorphism
$e:S'\simeq S$ such that $\operatorname{Int}(g)\circ j'=j\circ e$.
Lifting $g$ through the open immersion of the identity component shows
that $g\in G^\circ(k)$. Precomposition by $e$ preserves the image of $j$.
After evaluating the conjugation identity on points, membership of
$gxg^{-1}$ in that image amounts to an equality
$gj'(y)g^{-1}=gxg^{-1}$ for some $y\in S'(k)$. Cancellation gives exactly
membership of $x$ in the image of $j'$.
