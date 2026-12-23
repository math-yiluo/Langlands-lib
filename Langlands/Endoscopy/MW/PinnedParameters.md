# Central Weil parameters in pinned coordinates

The triplet of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.5, involves a class in $H^1(W_F,Z(\widehat G))$ with associated character. I.1.13 discusses the character via abelianization. This module states the change of coordinates relating the pinned classes of `Triplet` to the character construction of `CharacterExtension`.

For a connected reductive group over a characteristic-zero field and a geometric pinning with torus $T$ defined over the field, `pinnedProjection` is the map $p:X_*(T)\to\pi_1(G)$ induced by the torus inclusion. Its kernel is the integral coroot span. Let $W$ be a topologized group with a continuous projection to the absolute Galois group, with no requirement of surjectivity. `InPinnedCoordinates` relates a continuous cocycle $a$ in fundamental group coordinates to a pinned cocycle $b$ by
$$
 b(w)(y)=a(w)(p(y)).
$$
The pinned action uses the star action. Its Weyl correction acts trivially on the coroot annihilator, which explains why the formula is equivariant.

`PinnedParametersStatement` asserts that this formula gives a unique multiplicative equivalence on cocycles and identifies `SameParameter` exactly with equality in the pinned cohomology group. For any family $R$ extending a torus law there is a unique homomorphism $\omega$ from pinned classes to characters satisfying $\omega([b])=R_G(a)$ for all such representatives. These characters are continuous on rational points. The statement is derived from the cocharacter presentation and the quotient by coboundaries. It assumes a character family with the properties in `ExtendsLaw` and does not fix its reciprocity convention.
