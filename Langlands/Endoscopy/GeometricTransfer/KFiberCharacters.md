# The character pushout of the auxiliary fibre product

Mœglin–Waldspurger I.2.2, p. 29 introduces the fibre product $T_1$ of an auxiliary torus and a source torus over the norm torus. This module constructs the corresponding pushout in character coordinates and its conjugation action. In additive notation, let $M$ and $H$ be the source and auxiliary character groups, and let $q:M\to R$ be the surjection to the relations of a presentation, as in `KEnclosingDifference`. The norm torus character group is modeled by $\ker q$. `Difference.Fiber` takes an equivariant map $i:\ker q\to H$ and a group section $l$ of $q$. `exists_splitting` gives such a section when $R$ is free over the integers, by projectivity.

The pushout is written as $H\oplus R$. The auxiliary map is the first inclusion and the source map is

$$ m\longmapsto (i(m-l(q(m))),q(m)). $$

`source_ker` shows the two maps agree on the norm torus characters. Given compatible maps $f,g$ from the respective factors to a commutative group, `descend` uses $(h,r)\mapsto f(h)+g(l(r))$. The factor identities and `unique` prove its universal property. Uniqueness follows since the image of $l$ under the source map gives the entire second summand.

`action` descends the actions on the two factors. The factor identities show its square is the identity, allowing an arbitrary integral section without any equivariance requirement on $l$. Its second coordinate is the action on the relations. This gives `factor`, whose character map is the second projection followed by inclusion of the relations into $M$. The underlying group is a lattice when $H$ and $R$ are lattices. Identification of the input character maps with a particular pair of auxiliary and source tori is external to this construction.
