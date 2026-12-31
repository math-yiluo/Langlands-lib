# Local coordinates for adelic torsor frames

Let $L$ be a diagram of discs and punctures over a scheme $Y$, and $H$ a group scheme on $Y$. Write $U_i$ for the image of restriction of $H$-sections from the disc at $i$ to its puncture. `FrameDiagram.units` is the subgroup of adelic sections that extend at every index. Membership is equivalent to membership in each $U_i$, by the simultaneous extension criterion for tuples.

For a restricted family of centralizers $J_i$ with models $M_i$, `LangSubgroup.OrbitFamily.FrameCoordinates` consists of group isomorphisms $e_i$ from $J_i$ to puncture sections, matching $M_i$ with $U_i$ outside a finite set. The subgroup `level` is $e_i^{-1}(U_i)$ at *every* index, including the exceptional ones.

The coordinate maps induce `equiv` between the two restricted products. Indeed the two integrality tests agree cofinitely on every tuple, so both the coordinate maps and their inverses preserve restrictedness. The inverse image of `units` is exactly the product of the levels. A tuple supported at one index goes to the corresponding tuple of puncture sections, by evaluating both at and away from that index.

When the group comes by base change and the frame diagram carries a change of scalars, `action` transports the resulting endomorphism along `equiv`. Evaluation gives `localAction`, the analogous conjugate at the individual puncture. It preserves the level because a section extending over the disc transforms to the restriction of the transformed disc section, by compatibility of the change with the puncture inclusion.

These identifications follow from the restricted product and frame definitions. They leave the choice of local coordinates and the cofinite comparison of models explicit.
