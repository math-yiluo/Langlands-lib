# Covering representatives in the ambient connected centralizer

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–154, uses the simply connected cover of the derived group of the ambient connected centralizer in (5)–(6). This module places the smaller Levi in that group for each attached pair of intersected models.

## Nested centralizers

`FrameLeviCover.nested` considers $M=Z_G(A)$ and $H=Z_M(T)$ for split subtori $A$ and $T$ in the indicated groups over a field. Both centralizers are connected reductive. The inclusion of $A$ factors through the centre of $M$, hence through $H$ and its centre. The inclusion of $T$ in $M$ also factors through the centre of $H$. The largest central split torus $Z$ of $H$ therefore contains both images. Centralizing $Z$ in $G$ first forces membership in $M$ and then in $H$. Conversely $H$ centralizes $Z$. The proof works on subgroup functors, so the composite immersion represents $Z_G(Z)$ over all test schemes.

## Application to a surviving twist

Fix a common comparison based at one surviving twist and an `Attached` pair of models at any surviving twist. The generic fibre of the ambient reductive model gives `reductive`. Transporting the inclusion of the smaller model by the comparison isomorphism gives `large_levi` since precomposition by an isomorphism preserves the image subgroup functor.

`exists_descent` takes a split subtorus of the original fixed torus and a rational member of the geometric Lie orbit at the base twist. It realizes the torus as the member's centralizer, places the direction in it and takes the smaller Levi there. The nested centralizer lemma gives the required embedding in the ambient connected centralizer. `Descent.refinement` then supplies the translated differential and the covering representatives of `DiagramFrameRefinement` for this composite inclusion. The choice of split direction and existence of the rational member are separate inputs here.
