# Counting translates of a regular nilpotent eigenvector

`kpWhittakerOrbitBound` proves `KPWhittakerOrbitBoundStatement`. This is an algebraic lower bound designed for the growth estimate in the finiteness argument of Flicker and Kazhdan, *Metaplectic correspondence*, §§22–23. It treats a single congruence layer abstractly. The existence of an eigenvector and the description of conjugation on the layer are hypotheses.

Let $d=r+1$, let $R$ be a commutative ring with finite ideal $I$, and write $J$ for `kpWhittakerShift`, the lower shift matrix of size $d$. Suppose $\psi:R\to\mathbb C$ satisfies $\psi(0)=1$ and the maps $t\mapsto\psi(ta)$ distinguish all $a\in R$. Let $N$ be a subgroup of a group $G$ with a surjection $p:N\to M_d(R)$. Assume that each matrix $A$ congruent to the identity modulo $I$ is invertible and is realized by some $g\in G$ with
$$g^{-1}xg\in N,\qquad p(g^{-1}xg)=A^{-1}p(x)A\qquad (x\in N).$$

In a complex representation $\rho$ of $G$, assume that $v\ne0$ and
$$\rho(x)v=\psi(\mathrm{tr}(p(x)J))v\qquad(x\in N).$$
Then any finite dimensional subspace containing all vectors fixed by $p^{-1}(0)$ has dimension at least $|I|^{d(d-1)}$.

## Proof

Fix the first column of $A$ to be the first coordinate vector. In every other column add arbitrary elements of $I$ to the entries of the identity. The resulting matrices have distinct conjugates $AJA^{-1}$. Indeed, given the conjugate, multiplication by it recovers each next column from the preceding one.

Cyclicity of trace shows that $\rho(g)v$ has eigenvalue function $x\mapsto\psi(\mathrm{tr}(p(x)AJA^{-1}))$. Every such vector is fixed over zero. Surjectivity allows testing on every scalar multiple of each matrix unit. The separation hypothesis on $\psi$ thus recovers every entry of the conjugate. These distinct eigenvalue functions imply linear independence by induction on a finite relation. Subtract the eigenvalue of a chosen term from the operator at $x$ to remove that term. For each other term choose $x$ at which its eigenvalue differs from the removed one. Induction forces its coefficient to vanish. Counting the free entries now gives the bound.
