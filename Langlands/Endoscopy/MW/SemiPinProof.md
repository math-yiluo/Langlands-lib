# Composition and cancellation on points

`semiPin` proves the scalar transport lemma `SemiPinStatement`. Its application is the comparison of the Galois and pinning transitions in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.2, p. 4 and I.1.11, p. 16.

Project a twice pulled-back section to the original group. `Descent.pullbackComparison_hom_fst` and the formula for pulling back a point give the original section preceded by the composite of the two base maps. The second projection is determined by the section condition. This proves `tower`, hence also the formula for the inverse comparison. A section also commutes with changing an isomorphism by base change, by naturality of `baseChangeSectionHom`.

For composition, start with the inverse of the pinned tower comparison, follow it by the scalar extension of the first pinned isomorphism, then by the second. Apply the two section calculations to identify the map on points. Precomposition and postcomposition with linear pinned isomorphisms use scalar extension and direct composition respectively.

For cancellation, let $a$ and $b$ witness the pinning conditions for $f$ and $E\circ f$. Compose the pinned inverse of $a$ with $b$. On points of the form $f(x)$ this agrees with $E$, hence on all points by surjectivity. The source of $E$ is smooth, hence reduced, and locally of finite type. Equality on points over the algebraically closed field therefore gives equality of the isomorphisms.
