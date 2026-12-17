# Components of multiplicative torsors

For the spectral curve in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §4.4.1 (p. 59) and §5.1 (pp. 90–91), the symmetry groupoid is that of
invertible modules. Its component group as in §4.10 (pp. 71–72) can be
studied using the ordinary Picard group modulo connected families. The
comparison here applies over any field $k$ and to every $k$-scheme $Y$.

Given a `GmFrameEquivalence` $E$, `E.componentsEquiv Y` identifies
`picardComponents Y (Gm Y.left)` additively with `lineComponents Y`.
On a torsor it takes the class of the corresponding line bundle modulo
connected families. In particular the frame torsor of $L$ goes to the
component of $[L]$. Existence of $E$ is the separate `GmFrameStatement`.
The comparison concerns families with two rational parameters and uses no
atlas assumption.

A torsor family on $S\times_k Y$ in `picardComponents` has acting group
the pullback of $\mathbb G_{m,Y}$ along the projection to $Y$. `gmFamily`
changes the group to the multiplicative group of the product. To compare
restrictions along a section, `gmSectionComparison` checks the two group
isomorphisms on units of every test scheme. Both evaluate the same Laurent
coordinate, since the comparison of pullbacks preserves the projection.
Commuting change of group with pullback and composing the successive changes
then gives `gmFamilyFiberIso`. Thus `toClass_fiber` computes the line class
of a torsor fibre by ordinary pullback on the product.

The map to line components descends because isomorphic torsors give equal
classes and a torsor family gives a line family. Conversely, for every
ordinary class choose a torsor giving it. Any two choices are isomorphic.
For a family of classes on the product, choose such a torsor on the product
and apply the inverse of `gmFamily`. By the fibre calculation, both endpoint
choices have the components of the restrictions of this one family. Induction
on the generated relation now gives the inverse map. Surjectivity on classes
and uniqueness up to isomorphism verify both inverse identities. Finally,
the contracted product represents addition on torsor components, so the
product law of $E$ gives additivity.
