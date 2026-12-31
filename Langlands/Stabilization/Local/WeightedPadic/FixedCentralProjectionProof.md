# Projection to the fixed center

`fixedCentralProjection` proves `FixedCentralProjectionStatement`. The construction uses the duality and orthogonality of `centralApartmentPairing` on the full apartment.

Write $E$ for evaluation on rational characters, $a$ for character pullback, and $d$ for its given positive period. For a real additive functional $l$, form the new functional

$$
  \chi\longmapsto d^{-1}l\left(\sum_{j=0}^{d-1} a^j\chi\right).
$$

The sum is fixed by $a$ and unchanged on replacing $\chi$ by $a\chi$, by shifting the range and using periodicity. The average is linear in $l$, agrees with $l$ on fixed characters and leaves invariant functionals unchanged. Apply the inverse of $E$ on the central subspace to obtain the vector $P l$.

Torus transport preserves central directions because it permutes relative roots. Evaluation intertwines transport and character pullback because every character kills the inner correction. Hence $P l$ is fixed by injectivity on the center, and $P(E x)=x$ for fixed central $x$.

For any fixed $x$, $E x$ is invariant. If it vanishes on fixed characters, applying it to the orbit sums gives $E x=0$. Full-apartment orthogonality then applies. Conversely, $x-P(E x)$ has zero evaluation, so is orthogonal to $P(E x)$. If $x$ is orthogonal to all fixed central vectors, subtraction gives zero squared norm for $P(E x)$. Thus $E x=E(P(E x))=0$ as required.
