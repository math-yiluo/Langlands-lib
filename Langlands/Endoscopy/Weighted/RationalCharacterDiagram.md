# Changing the presentation of the rational Levi

These are derived changes of variables for `OrbitExpansion` and `TorusAbelianization`. In the comparison of coefficients in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, the Levi appears both as a group of rational points and as a subgroup of the original rational group.

`TorusAbelianization.along` precomposes the rational point map by a homomorphism $u$. An abelianization representative for $u(g)$ is then a representative for $g$, so the pulled back character has the same parameter. `OrbitExpansion.CharacterDiagram.along` applies this fact when $u$ carries the new inclusion to the old one. Only the rational inclusion identity and the parameter identity require new proofs. The complex maps and pairings stay unchanged.

For a group isomorphism, `OrbitExpansion.alongEquiv` sends each rational point to its image and uses the inverse isomorphism in the abelianization. The stabilizer element, central shift and witnesses for the pointwise conjugations remain the original ones. `Unramified.RationalLevi.equiv` gives the isomorphism in the Levi case by restricting the given injective homomorphism to its specified image.
