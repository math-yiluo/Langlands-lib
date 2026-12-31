# The matrix Weyl action on the geometric torus

In Arthur, *A stable trace formula II. Global descent formulas*, §3, pp. 40–41, the Weyl groups on the geometric and dual sides are identified on a common torus. `ActsOnTorus a w d` states that the action of $w$ on dual points equals pullback by $d^{-1}$ for an automorphism $d$ of the geometric torus. The inverse makes this compatible with multiplication of normalizing points.

The action laws follow from composition of pullbacks. The torus automorphism is unique because complex characters separate the cocharacters, which determine morphisms from the split geometric torus. Conversely the automorphism determines the element of `matrixWeyl` since this group acts faithfully on the dual points.

`compare` translates `ActsOnTorus` into an equation on the embedded dual torus for any representing matrix. `exists_aut` uses the geometric comparison of a matrix representative, and `normalizes` applies the dual model comparison to the inverse element. In the other direction, `exists_weyl` starts with a geometric normalizing point, applies the same comparison, proves the resulting matrix normalizes the embedded dual torus using both directions of the torus isomorphism, and takes the inverse Weyl element. Finally `inner_iff` uses the matrix criterion for `TorusMatch.Induced` to recognize membership in the endoscopic inner Weyl subgroup.
