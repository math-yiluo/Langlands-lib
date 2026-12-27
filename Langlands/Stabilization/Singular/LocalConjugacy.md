# Rational classes of the geometric conjugation action

Let $F$ be a field of characteristic zero, $G$ a connected reductive group over $F$, and $x\in G(F)$ with connected reductive full centralizer $I=G_x$. Write $\Gamma=\mathrm{Gal}(\bar F/F)$ with its Krull topology. `ConjugationSpace G` is a copy of $G(\bar F)$ with the coefficient action of $\Gamma$ and the left action $g\cdot z=gzg^{-1}$ of $G(\bar F)$. The fixed base point `conjugationBase x` is the extension of $x$.

`LocalConjugacyStatement` asserts that the center of $G(\bar F)$ fixes this base point, the Galois orbit map of each geometric group element is locally constant, and the geometric stabilizer identifies equivariantly with $I(\bar F)$ by the inverse of the inclusion onto its image.

Index the Galois-fixed elements of this geometric orbit modulo the fixed group by `RationalClasses`. There is a family $y_c\in G(F)$ in the stable class of $x$ with connected reductive full centralizers. Each stably conjugate rational element is conjugate over $F$ to $y_c$ for exactly one index $c$. If $gxg^{-1}$ is the geometric image of $z\in G(F)$, then $z$ is conjugate over $F$ to the representative indexed by the class of that transporter $g$.

This is a derived identification for the rational conjugacy sum in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §7, Proposition 7.5. The connectedness hypothesis allows the neutral-centralizer definition of stable conjugacy. The identification also applies to positive-dimensional noncommutative centralizers.
