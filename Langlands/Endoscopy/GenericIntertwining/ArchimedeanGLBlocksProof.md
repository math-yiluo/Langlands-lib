# From archimedean general linear blocks to the split central action

`archimedeanGLBlocks` proves `ArchimedeanGLBlocksStatement`. For each
split central cocharacter $y$, it gives both membership of
$\operatorname{eval}(y,-1)$ in $H$ and its scalar action by $\tau(y)$.
The proof uses the determinant calculation in
[`GLCentralNegOne`](../../Representation/Archimedean/GLCentralNegOne.md)
and the signed block generation argument of
[`classicalCentralBlocks`](ClassicalCentralBlocksProof.md).

## Block tests inside a subgroup

`centralBlocks_subgroup` is the signed block criterion of
`ClassicalCentralBlocksStatement` for a representation $\pi$ of a
subgroup $H\le G$, at an arbitrary unit $t$. Consider the split central
cocharacters $y$ such that $\operatorname{eval}(y,t)$ lies in $H$ and acts
by $\tau(y)$. They form an additive subgroup of the split centre.

* Zero evaluates to $1$.
* Evaluation is additive (`CentralBlocks.eval_add`), and $\tau$ and
  $\pi$ are multiplicative.
* Inverses follow from $\operatorname{eval}(-y,t)\operatorname{eval}(y,t)=1$.

A coordinate function that vanishes on the split centre gives the zero
block. For a nonzero coordinate function the hypothesis gives $m\in H$
with the matrix of the block at $t$. Injectivity of the frame's reading
map (`Frame.Realizes`) identifies
$m$ with the evaluation of the block (`Frame.represents_eval`). The signed
blocks generate the split centre (`CentralBlocks.generate`), so the
subgroup is everything.

## The action on the span of the generators

Fix $m\in H$ and a lattice vector $y$. Take $z=f(x)$ in
`ArchimedeanGLBlocks.realGenerators π m τ y`. Its block has an irreducible $(\mathfrak g,K)$-module and
Langlands parameter `ds`, so
`Block.gkRep_neg_one_of_realLanglandsParameter` makes $-1$ act on its
$K$-finite functions by $c=\det(\mathrm{realModel}\ ds)(j)$. The Hilbert
representation $\sigma$ is infinitesimally equivalent to the block. It is
topologically irreducible, or its smooth $K$-finite vectors are dense.
Then `Block.neg_one_eq_of_isTopologicallyIrreducible` or
`Block.neg_one_eq_of_dense` gives $\sigma(-1)=c\cdot1$.

Applying $-I_s$ twice to a nonzero vector in the block's irreducible
$(\mathfrak g,K)$-module gives $c^2=1$
(`ArchimedeanGLBlocks.mul_self_eq_one_of_forall_smul`). This argument
works even when $f(x)=0$ and uses no order-two assumption on $j$.
If $\tau(-y)=c$, then $\tau(y)=\tau(-y)^{-1}=c^{-1}=c$
(`ArchimedeanGLBlocks.toMul_eq_of_or`). In either orientation
$\tau(y)=c$. With $\iota(-1)=m$ and $\chi(-1)=1$, the intertwining
relation gives
$$
 \pi(m)z=\chi(-1)\,f(\sigma(-1)x)=c\,f(x)=\tau(y)\,z
$$
(`ArchimedeanGLBlocks.realGenerators_action`). The complex case
`ArchimedeanGLBlocks.complexGenerators_action` is identical, with
`Block.gkRep_neg_one_of_complexLanglandsParameter` and the determinant of
`complexModel ds` at $-1$.

Hence every generator lies in the kernel of $\pi(m)-\tau(y)$. When the
generators span, $\pi(m)$ acts by $\tau(y)$ on the whole space
(`ArchimedeanGLBlocks.block_action`).

## The statement

`archimedeanGLBlocks` applies `centralBlocks_subgroup` at $t=-1$. The
hypothesis on the span of each nonzero signed block supplies the required
scalar action via `ArchimedeanGLBlocks.block_action`.

`archimedeanGLBlocks_levi` treats a representation $\pi$ of the Levi `D.M`
itself. Its conclusion
$\pi(\operatorname{eval}(y,-1))x=\tau(y)x$ has the form of the conclusion of
`ClassicalCentralBlocksStatement`, and it is obtained from
`classicalCentralBlocks` with the same block tests.
