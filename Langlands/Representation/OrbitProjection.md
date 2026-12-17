# Fixed tensors and projection to a branch

This is a module version of descent from a branch on the normalized cover
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.8, p. 49.
The group $G$ permutes the branches, and the stabilizer of a chosen branch
is generated in the tame application by a single rotation $s$.

Let $G$ act on an $R$-module $M$ by $\rho$. For an $R$-linear map $r:M\to N$
and an endomorphism $\gamma$ of $N$, `OrbitProjection ρ r s γ` says that
$\gamma r=r\rho(s)$ and that every function $F:G\to N$ satisfying
$F(sg)=\gamma F(g)$ has a unique expression $F(g)=r(\rho(g)x)$.
The definition does not require that $G$ be finite.

Let $R$ be an algebra over a field $K$, and let $V$ have a finite basis
over $K$ and a representation $\tau$ of $G$. The lemma `descend_tensor`
proves the corresponding existence and uniqueness after tensoring with $V$
by taking coordinates in that basis. `fixedEquiv` gives the $R$-linear
isomorphism
\[
 (M\otimes_K V)^G \longrightarrow
 \{y\in N\otimes_K V\mid (\gamma\otimes\tau(s))y=y\}.
\]
The source uses the diagonal action. The map is projection $r\otimes 1$.
For a fixed tensor its translated projections have values
$(1\otimes\tau(g^{-1}))y$, where $y$ is the projection at the identity.
Conversely, if $y$ satisfies the displayed equation, those values obey the
descent condition with $\gamma\otimes 1$. The unique tensor with those
projections is invariant, since every diagonal translate has the same
projections. This proves both surjectivity and injectivity.
