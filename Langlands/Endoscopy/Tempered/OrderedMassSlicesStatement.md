# Regular mass slices for an ordered ordinary diagram

`Langlands.Endoscopy.Tempered.OrderedMassSlicesStatement` combines the
three transversals of `OrderedLieClassesStatement` with `StableRowSlices`.
This auxiliary result is motivated by the comparison of regular germ
coefficients in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local Intertwining
Relations and Co-tempered A-packets of Classical Groups*,
arXiv:2410.13504v3, Appendix D.4, pp. 188–189.

Let $F$ be a nontrivially normed nonarchimedean local field of characteristic
zero with algebraic closure $K$. Take affine group schemes $G,H,L,R$ locally
of finite type over $F$, an ordinary context for $G,G,H$ with pinned dual
groups and identity twist, and ordinary data satisfying `OrdinaryGeometry`.
Assume $L,R$ are connected reductive. The two morphisms from $H$ to $L,R$
induce the specified continuous linear isomorphism from the Lie algebra
of $H$ to the product of the two factor Lie algebras.

Take three convergent kernels on $G,L,R$ for the same additive character.
Assume regularity of the points of the source and projected rows.
For each group take a map from its Lie algebra to its rational points,
a character germ, and representatives $N_r$ for its regular terms. Assume
`StableRowSlices` for these data with the group Haar measure and pairing
of the corresponding kernel.

Fix an ordered row with a diagram from its endoscopic element to $x$.
The three kernel rows admit nonnegative real masses $m_j$ independent
of the scalar $t\in F^\times$ with $\lVert t\rVert<1$. For every such $t$,
the powers of $t^2$ tend to zero and `dilationRadius t` has norm less
than one. On each row, `IncidentMassSlices` supplies an index function
$J$ for that $t$. For every rational conjugate $z$ of $N_r$,

$$
z\in\overline{\{t^{2n}\operatorname{Ad}(h^{-1})X_j:
                  n\in\mathbb N,\ h\in G(F)\}}
\quad\Longleftrightarrow\quad j=J(r),
$$

with the appropriate group and row points $X_j$ in each case.
`KernelRows.MassSlices` gives the nonzero Cartan frame masses and the
regular slices for every further weight $w$. Weighting the row by the
discriminant factor times $m_j w_j$ gives the slice weight $w_{J(r)}$.
The rational conjugacy clause allows using the image of a pinned vector
once its orbit has been identified.
