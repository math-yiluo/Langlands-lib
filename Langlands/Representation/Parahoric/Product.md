# Restriction after induction for a genuine product

`Pair.IsProduct` means that $U,V$ are closed in $G$ and multiplication
$U\times L\times V\to G$, $(u,l,v)\mapsto u\iota(l)v$, is bijective.
The continuous map $\iota$ and normalization hypotheses are part of
`Pair`. This isolates the product part of Dat, Definition 2.1, from the
condition on an open normal basis. For profinite $G,L$ this part alone
suffices over $\mathbb C$ for `resIndIso`, the natural isomorphism
$R I\cong\mathrm{id}$ of Dat, Corollary 2.9(ii), and Crisp–Meir–Onn,
Theorem 2.20(2). The isomorphism is the counit of $R\dashv I$.

The following proof uses the function model. Compactness and the Hausdorff
property make the middle coordinate $m:G\to L$ continuous. Given $x$ in a
smooth $L$-representation $M$, set $f(g)=m(g)x$. Normalization of $U$ gives
left equivariance. Smoothness of $x$ makes $f$ locally constant, hence
right invariant under an open normal subgroup by compactness and the
profinite factorization lemma applied in one variable. Since $f(uv)=x$,
two applications of `map_avg_const` show that `standard` applied to $f$
has value $x$ at one. By `rightCounit_apply` the counit is surjective.

In the other direction, each vector of $R I M$ is a left $V$-invariant,
right $U$-invariant function with left $L$-equivariance. Inverting the
product decomposition gives $G=V\iota(L)U$, so the value at one determines
the function. On $R I M$ this evaluation equals the counit after the
ordered image automorphism `resOp`. The automorphism is surjective,
so injectivity of evaluation implies injectivity of the counit.
