# Unramified integral cocycles via the Lang equation

The vanishing of first cohomology on unramified integral points is used in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.6, p. 159 and in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.4, p. 155. `IntegralFrobenius` isolates the conditions on a comparison
between an unramified integral group $A$ and a completed group $Q$ needed
to apply the [integral Lang theorem](../../BaseChange/Unitary/LangIntegralPoints.md).

Let $\Gamma$ be compact with a subgroup $I$ acting trivially on $A$ and
an element $\phi$ whose nonnegative powers times $I$ are dense. Orbit maps
on $A$ are locally constant. Suppose $A$ embeds into $Q$ intertwining $\phi$
with an endomorphism $F$ and every periodic point of $F$ lies in its image.
`boundary` proves that each locally constant cocycle $z$ trivial on $I$ is
a coboundary when $b\mapsto b^{-1}F(b)$ is surjective on $Q$.

By compactness two distinct nonnegative powers of $\phi$ have the same
cocycle value. The cocycle law gives $z(\phi^n)=1$ for their positive
exponent difference $n$. Solve the Lang equation for $z(\phi)$ in $Q$.
Induction shows $b^{-1}F^n(b)$ is the image of $z(\phi^n)$, so $b$ is
periodic. Pulling it back to $a\in A$ yields $z(\phi)=a^{-1}\phi(a)$.
The cocycle law proves the equality on all nonnegative powers, and inertia
triviality and local constancy extend it by density.

`boundary_integral` applies this to completed integral points of a smooth
affine group scheme over the integers of a nonarchimedean local field with
connected special fibre, using arithmetic Frobenius. The comparison embedding,
periodic descent and Galois action data remain hypotheses in this specialization.
