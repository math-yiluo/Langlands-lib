# Ind-projectivity of the affine Grassmannian of a reductive group

`Langlands.Ngo.reductiveGrassmannianIndProjective` proves
`Langlands.Ngo.ReductiveGrassmannianIndProjectiveStatement`. Let $k$ be a
finite field, $K/k$ a finite extension and $G$ a reductive group scheme
over $\operatorname{Spec}K[[t]]$. For a commutative $k$-algebra $A$, set
$S_A=K\otimes_k A$. The functor

$$A \longmapsto \mathrm{Gr}_G(S_A)$$

classifies $G$-torsors on $\operatorname{Spec}(S_A[[t]])$ with a section
over $\operatorname{Spec}(S_A((t)))$, up to isomorphism. It has a sequence
of projective $k$-schemes with closed immersions as transitions. Their
points inject naturally and compatibly into the functor and exhaust it
on every $A$.

## Proof

1. `Langlands.GroupScheme.Loop.reductiveLinearClosedEmbedding` uses
   reductivity to give a rank $r$ and a closed immersion on affine tests
   from $\mathrm{Gr}_G$ to the Grassmannian of $\mathrm{GL}_r$ over $K[[t]]$.
2. A finite field is perfect, so instance search supplies separability of
   $K/k$. With $d=[K:k]$, `Langlands.Ngo.exists_residueLinearEmbedding`
   evaluates the map from the first step at $S_A$ and then restricts scalars
   on lattices. Its first implication gives a closed immersion on affine
   tests $\beta$ into the Grassmannian of $\mathrm{GL}_{rd}$ over $k[[t]]$.
3. `Langlands.GroupScheme.Loop.glGrassmannianProjective` supplies a
   presentation $P$ of this general linear Grassmannian by projective
   $k$-schemes.
4. `Langlands.IndSchemePresentation.closedSubfunctorStatement` pulls $P$
   back along $\beta$. The resulting `IndSchemePresentation` $P'$ already
   includes closed transition maps. Each stage of $P'$ is a closed
   subscheme of the corresponding stage of $P$, so the projectivity clause
   of the same theorem gives `P'.Projective` from `P.Projective`.

## Comparison with the literature

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), §3.1, printed p. 39 (`ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
states ind-projectivity for a quasi-split form on Noetherian affine tests.
Here $K$ is the residue field and $t$ the uniformizer. A section on the
punctured disc gives the trivialization in Ngô's description. The Lean
proof works for every reductive $G$ as above and all commutative $k$-algebras.

The reduction to a closed subfunctor parallels the affine-quotient case
in the proof of Pappas and Rapoport, *Twisted loop groups and their affine
flag varieties*, Adv. Math. **219** (2008), Theorem 1.4, printed pp. 125–126
(`pappas-rapoport-2008-twisted-loop-groups`, SHA-256
`e7e3fc5e27f9e2d7b16e381c4674ad171e90870e0b3e38b44df98827525ad034`).
Their argument uses fpqc quotients of loop groups. The Lean proof uses
framed torsors and makes the passage from $K$ to $k$ explicit in step 2.
