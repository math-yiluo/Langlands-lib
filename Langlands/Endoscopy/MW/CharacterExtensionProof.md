# Descent through a z-extension

`characterExtension_spec` proves [`CharacterExtensionStatement`](CharacterExtension.md). The auxiliary constructions are private declarations in the namespace `CharacterDescent`.

Fix a z-extension $p:H\to G$ with kernel $Z$. The proof transfers `zExtensionPointSurjectivity` to rational points by the natural equivalence with affine points. Scheme-theoretic exactness identifies the kernel on rational points with the image of $Z(F)$.

The derived subgroup of $H$ is simply connected. `cocenterQuotientExistence` gives an fppf quotient $q:H\to T$ by it onto a torus. By `weilPullback_spec` its pullback is bijective on cocycles and reflects the coboundary relation. `toTorus` is the inverse. The character `upstairs` for $c$ on $H$ evaluates the given law for `toTorus` of $c$ at $q(y)$. For any homomorphism $f:H\to U$ to a torus, `LocalDuality.exists_factor_cocenterQuotient` writes $f$ as $q$ followed by a torus morphism. Thus the character for $f^*b$ is $L_U(b)\circ f$ by naturality. Applying this to the composite with a second cocenter proves naturality between covering groups.

For $c=p^*a$ the character on $H(F)$ kills $Z(F)$. Indeed the restriction of the torus parameter to $Z$ is trivial by the zero-map law. `down` uses `MonoidHom.liftOfRightInverse` to obtain a character on $G(F)$, and checking after lifting shows multiplicativity in $a$. For continuity, the rational point groups are locally compact Hausdorff and the source is second countable by the corresponding theorem for affine scheme points. The surjective continuous homomorphism $p$ on points is therefore open. Its quotient topology lets continuity of the upstairs character descend.

Given $f:G\to G'$ and arbitrary z-extensions on the two sides, `zExtensionMorphismDomination` provides a further z-extension of $G$ mapping compatibly to both. Lifting a point there reduces naturality to the upstairs comparison. Hence choosing one extension per group gives a natural family. The torus case follows from the formula for a map into a torus, and reflection of coboundaries along $q$ gives constancy on classes.

For any family with the required properties, naturality at $p$ and $q$ forces the evaluation formula. The chosen cocenter always provides a presentation, so the formula and point surjectivity give uniqueness.
