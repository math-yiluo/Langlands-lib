# Linear embeddings of residue-extension affine Grassmannians

Let $K/k$ be a finite separable extension of degree $d$ and $G$ a group
scheme over $\operatorname{Spec} K[[t]]$. Write $\mathrm{Gr}_G$ for
`Langlands.GroupScheme.Loop.grassmannian G` on commutative $K$-algebras.
Given a natural transformation $\alpha$ from $\mathrm{Gr}_G$ to the affine
Grassmannian of $\mathrm{GL}_r$ over $K[[t]]$,
`Langlands.Ngo.exists_residueLinearEmbedding` constructs a natural map
on commutative $k$-algebras

$$\beta_A : \mathrm{Gr}_G(K\otimes_k A) \longrightarrow
  \mathrm{Gr}_{\mathrm{GL}_{rd}/k[[t]]}(A).$$

If $\alpha$ is a closed immersion on affine tests, so is $\beta$.
The same implication holds for immersions on affine tests. Both properties
concern the same map $\beta$.

## Proof

Put $S_A=K\otimes_k A$. The proof composes two maps

$$\mathrm{Gr}_G(S_A) \xrightarrow{\alpha_{S_A}}
  \mathrm{Gr}_{\mathrm{GL}_r/K[[t]]}(S_A) \xrightarrow{\gamma_A}
  \mathrm{Gr}_{\mathrm{GL}_{rd}/k[[t]]}(A).$$

The first map is `Functor.whiskerLeft` applied to
`Langlands.CommAlgCat.extendScalars` and $\alpha$. Since $K$ is finite
free over $k$, `Langlands.affineImmersionExtendScalars` preserves both
immersion properties under this precomposition.

For the second map `Langlands.GroupScheme.Loop.restrictScalarsClosedEmbedding`
gives a closed immersion on affine tests. In lattice coordinates this is
restriction from $S_A[[t]]$ to $A[[t]]$. A $k$-basis of $K$ expands the
$r$ coordinates to $rd$, and the image consists of lattices stable under
$K$. Separability is used in that comparison to recover projectivity over
$S_A$ from projectivity over $A$ for the finite truncation quotients.

The two composition clauses of `Langlands.affineImmersionComp` give the
two implications, since $\gamma$ is a closed immersion in either case.

## Application

This comparison is derived for the disc with residue field extension in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), §3.1, printed p. 39 (`ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The argument applies to any finite separable extension of fields. In the
finite field case, `Langlands.Ngo.reductiveGrassmannianIndProjective`
uses the closed immersion implication to obtain projective stages over $k$.
