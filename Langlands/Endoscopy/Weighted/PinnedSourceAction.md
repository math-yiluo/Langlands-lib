# Transport of the connected centralizer at a surviving source

This module gives the ambient geometric action needed for the Lie centralizer in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.4. It applies to `SourcePlacement` from `PinnedSourceJordan`, including when the endoscopic Jordan point has no integral position. The coefficient calculation adapts that of `PinnedTranslatedWeights` to the full frame conjugator.

Write $g$ for the image of the composite conjugator in the ambient group, $x$ for the image of the rational source coordinate, $v$ for the image of the torus lift and $t$ for the pinning correction. The twisted conjugation in `torsion_eq` retains the action of the pinned automorphism on the conjugator. Applying the Levi inclusion and using the inverse correction for the origin gives $gx=vt\delta(g)$ in `translated_eq`, where $\delta$ acts at the rational base point. There is no condition that $g$ be fixed by this action.

`conjugator` is the geometric inner isomorphism by $g$. The automorphism `action` is the pinned action followed by conjugation by $v$. Substitution of the preceding identity intertwines the source adjoint action and `action` on geometric points. The coefficient equivalence and extensionality for the connected reductive ambient group give the equality of morphisms `adjoint_square`.

`fixed` identifies the geometric source centralizer, with its inclusion followed by `conjugator`, as the connected fixed group of `action`. The proof base changes the source fixed group and transports its full representing subgroup by the ambient isomorphism, retaining the same open immersion of the connected group. The comparison with a pinning on a barred group requires further data on the torus and its cocharacters.
