# Projectivity of chains on nonempty flags

Let $G$ act on the vertices, preserving the relation $R$, and suppose every vertex has compact open stabilizer. `Action G R` records these hypotheses. For a smooth complex representation $A$, `diagonal` acts on finitely supported chains by translating every vertex and acting on the coefficient. A singleton is fixed by the intersection of open subgroups fixing its coefficient and its finitely many vertices. By addition, every chain is smooth. The strict flags of each length are stable under the action, giving the smooth subrepresentation `term`.

The following lifting argument is internal to the resolution. Assume $G$ is a Hausdorff totally disconnected topological group. For any epimorphism $q:X\to Y$ of smooth representations, restriction to a compact vertex stabilizer $K$ is still surjective. All coefficients of the restricted $Y$ have compact support since $K$ is compact. The Library theorem `CompactCoefficient.projective_of_compactCoefficients` gives a lift of the identity of this restriction through the restricted $q$. Thus `section_exists` gives a $K$-equivariant linear section.

Choose a representative $r$ of each orbit and transport the section there to each vertex $x$ using an element $t_x$ carrying $r$ to $x$. The element $t_{gx}^{-1}g t_x$ stabilizes $r$, so the transported family satisfies

$$
 S_{gx}(g y)=g S_x(y),\qquad q S_x(y)=y.
$$

For a morphism $f$ from the chains of positive length to $Y$, lift the value of $f$ on each singleton by the section indexed by its first vertex. Extend by linearity using the finite support sum. The first identity proves equivariance on singletons, and the second proves the lift composes to $f$. `term_induction` extends both assertions to all chains, proving `projective_term` in the ambient smooth category. Only nonemptiness of the lists is needed to choose the vertex. There is no finite generation condition on $A$ or on the set of orbits.
