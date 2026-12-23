# Sections over a strictly henselian local scheme

In §7.6.1 of *Le lemme fondamental pour les algèbres de Lie* (pp. 125–126), Ngô uses the identification of the special fibre of the group homology complex with its direct image to the residue field. Adjunction gives classes acting by cap product, in particular those of degree $-1$. The specialization of these classes also enters Lemma 7.7.5 (p. 130).

`StrictLocalSectionsStatement` formulates the lifting of individual classes in the pro-étale module category. Let $X=\operatorname{Spec} R$ for a strictly henselian local ring, and let $t$ be its closed point. Use the geometric points given by algebraic closures of residue fields. The statement asserts that the regular coefficient module $A$ is projective and that the germ map from global sections of each module to its geometric fibre at $t$ is an isomorphism of abelian groups.

For any complex $K$ in the derived category and integer $n$, `sectionValue` gives a bijection
$$
\operatorname{Hom}(A[-n],K)\longrightarrow H^n(K)_{\bar t}.
$$
It takes the induced map on cohomology, evaluates at the unit, and takes the germ using `terminalLift`, the lift to the identity neighbourhood. For another point $s$, any natural transformation of fibres from $t$ to $s$ transporting germs along the given morphism of site points sends this value to the value of the same morphism at $s$.

This is a degreewise formulation. It makes no assertion about a cap product, a splitting of the homology complex, or the existence of a chosen specialization between points.
