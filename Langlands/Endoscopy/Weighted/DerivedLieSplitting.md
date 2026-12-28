# Restriction of the geometric Lie splitting to the derived cover

The normalization problem in Mœglin–Waldspurger I.6.3 (13), p. 164, motivates restricting a splitting for a covering Levi. This module derives the restriction from the structure of the reductive group and a condition on the two kinds of pinned products.

Let $S$ be an affine reductive group with chosen maximal torus and simply connected derived cover $c$. Over an algebraically closed extension, take a Lie splitting at a Galois-fixed Lie point of $S$. `derivedAction` uses the projection from the cover to act on the same Lie algebra. This keeps the original point, including its central component. `derivedCompatible` verifies compatibility of this action with coefficient automorphisms. The stabilizer for the restricted action is the preimage of the original one.

By central torus surjectivity and lifting on geometric points, the conjugator $g$ is a central element times the projection of a point of the cover. Its central factor fixes the Lie point by the scheme-centre action on the tangent kernel. The inverse of this factor is therefore a stabilizer element $u$ with $g u$ in the image of the cover. Conjugation by $u$ fixes every normalizer word.

`restrictDerived` assumes the derived group is simply connected and the coroot products and normalizer words lie in the abstract commutator subgroup on points. The projection is then injective and its range contains all these products by `LeviDerivedInjection`. Choosing lifts and using `central_offset` constructs a `LieSplitting.Restriction`. Its inclusion is the given cover projection. The commutator condition here concerns the individual products before combining them into the splitting cocycle.
