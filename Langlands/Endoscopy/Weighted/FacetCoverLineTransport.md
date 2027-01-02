# Semilinear transport of opposite root coordinates

`CoverConstruction.transport` concerns two normalized linked pairs in the split ambient group. Let $K=F^{\mathrm{sep}}$, let $g$ be the chart element and let $z$ be an ambient geometric point. Suppose $\operatorname{Int}(z)\sigma$ carries chart torus points into chart torus points and its derivative sends the specified root vector at $a$ to $c$ times the vector at $b$, with $c\in K^\times$. The positive and negative parameters then transform respectively by

$$s\longmapsto c\,\sigma(s),\qquad s\longmapsto c^{-1}\sigma(s).$$

## Identifying the positive map

In the pinned coordinates the twisting element $n$ corresponds to $g^{-1}z\sigma(g)$. The pinned torus descends to $F$. Applying its Galois comparison with $\sigma^{-1}$ shows that conjugation by $n$ carries its points into the torus. By `chart_normalizes`, $n$ acts through a torus automorphism. The point comparison `chart_conjugate` translates the original action to rational Galois conjugation followed by conjugation by $n$.

The transported line is the conjugate by $n$ of `KostantGalois.lineConjugate` of the positive map. Equivariance transports its weight by Galois and the normalizing automorphism. Naturality of the adjoint representation first removes the chart conjugation from the derivative hypothesis. The Lie algebra base-change equivalence and the derivatives of inner and Galois conjugation then identify the derivative of the transported map with $c$ times the target derivative.

A nonzero vector belongs to at most one weight space. Since the target derivative is nonzero, the transported weight is exactly the target root. `KostantGalois.eq_of_isTorusEquivariant'` now identifies the transported map with the target positive map precomposed with scaling by $c$. Evaluation of the Galois conjugate at $\sigma(s)$ gives the positive formula.

## Recovering the negative map

For each unit $v$, the two copies of the negative point with parameter $-v^{-1}$ form the opposite factor pair for the positive point with parameter $v$. Rational Galois conjugation preserves this property with the conjugated weight. Conjugation by $n$ transports the two subgroup memberships, and the triple product remains in the normalizer. Uniqueness of the opposite pair for the target positive point at $c\,\sigma(v)$ forces the two negative points to have parameter $-(c\,\sigma(v))^{-1}$. This gives the second formula for every nonzero parameter. At zero it follows from the identity point.
