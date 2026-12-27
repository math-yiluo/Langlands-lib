# Full and neutral masses on the completed Lie cosets

`Langlands.Ngo.FullPicardMassStatement` isolates the groupoid comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 8.2.7, p. 147. The statement concerns the actual Lie cosets over the completion $L$ of the maximal unramified extension of a nonarchimedean local field $F$. It allows any element of the unramified Galois group acting on $L$, with the valuation ring preserved in both directions. Geometric Frobenius is the intended application.

Let $J$ be an affine commutative group scheme locally of finite type over $F$, with a relative component model $D$, and let a reductive Lie orbit have centralizer $J$. Assume integral conjugation for the full model over $L$. Fix a neutral `CosetFibre` $A$ whose twisted groupoid is finite in the sense of finite isomorphism classes and finite automorphism groups. Write $P^0,P$ for the neutral and full local Picard quotients and $s,t$ for the coefficient operators.

`CosetFibre.HasFullMass` asserts the existence of a full action on the same Lie cosets, satisfying the representative laws and compatible with the permutation of $A$. Its twisted groupoid is finite, with a weight sending each object $(m,p)$ to the class of $p$ in the torsion of $P_t$. There is a surjection

$$r : ((P^0)_s)_{\rm tors} \longrightarrow (P_t)_{\rm tors}$$

which sends classes represented by generic centralizer points to classes represented by the same points. The two stable groupoid masses are equal.

For a fixed dual parameter $\xi$, `CosetFibre.torsionCharacter` restricts evaluation at $\xi^{-1}$, transported by $A$'s coordinates, to the torsion of the neutral coinvariants. If this character is $\chi\circ r$, then `A.weighted` equals the full groupoid mass weighted by $\chi$ on the indicated classes. If there is no such $\chi$, the neutral weighted mass is zero.

This comparison uses complex weights and is relative to the supplied coordinates. Identifying the character with a geometric one and relating the mass to a Haar-normalized integral are separate steps.
