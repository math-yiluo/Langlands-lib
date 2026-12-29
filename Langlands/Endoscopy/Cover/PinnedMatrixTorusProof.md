# Recovering the torus and the centre of a pinned matrix group

`Langlands.Endoscopy.Cover.pinnedMatrixTorus` proves
`PinnedMatrixTorusStatement`. Let $Y$ be the cocharacter lattice of the
original torus over the splitting field. Write $j$ for `D.torusEmbedding`
and $U_i(r)$ for `D.rootEmbedding i (ofAdd r)` at a simple index $i$.
Since $j(a)$ is the matrix of the image of `D.torusPoint a` under the
pinned torus inclusion, `D.matrix_mem_group` puts it in the fibre `B.dual`
over $1$. Write $J$ for $j$ with this restricted codomain.

## Embedding

By `PinnedDualGroup.exists_diagonal_torusEmbedding`, there is a single
change of basis $Q$ such that
$$
  Qj(t)Q^{-1}=\operatorname{diag}\bigl(t(y_k)\bigr)_k,
  \qquad y_k = D.\mathrm{datum}.\mathrm{weightMap}(\chi_k)\in Y,
$$
where the $\chi_k$ are characters of the pinned torus.
Any subgroup $S\subseteq Y$ containing all the $y_k$ is $Y$
(`all_weights`). Indeed, if $y\notin S$, `exists_dualPoint_ne_one` gives
a character of $Y/S$ with value different from $1$ on the class of $y$.
Its pullback $t$ to $Y$ satisfies $t(y_k)=1$ for every $k$. The diagonal
formula gives $j(t)=j(1)$, contradicting injectivity of $j$.

Now suppose $a:X\to\operatorname{AnalyticDual}(\rho)$ has continuous matrix
image. The $y\in Y$ for which $x\mapsto a(x)(y)$ is continuous form a
subgroup by continuity of multiplication and inversion in $\mathbb C^\times$.
This subgroup contains every $y_k$ by the diagonal formula and the embedding
$\mathbb C^\times\hookrightarrow\mathbb C$. Thus every evaluation is
continuous, which gives continuity of $a$ in the induced evaluation topology
(`continuous_of_matrix`).

Apply this result to the inverse of the bijection onto the matrix image.
Its composite with the matrix map is the continuous inclusion of the image.
Forward continuity follows from `PinnedDualGroup.continuity`, since
`AnalyticDual` uses the same character space and evaluation topology for
every action on $Y$. The bijection is therefore a homeomorphism. As the
inclusion of `B.dual` into the general linear group is itself an embedding,
$J$ is a topological embedding.

## Centre and simple root weights

Every central element of `B.dual` commutes with the torus, so
`PinnedDualGroup.centralizer` writes it as $J(a)$. For such a matrix,
`D.dual_eq` and `D.matrix_injective` identify centrality with commutation
of the corresponding group point with every complex point of `D.group`.
By `SplitPinning.characterValues_root_eq_one_of_commute` and
`SplitPinning.commute_of_simpleRoot_characterValues_eq_one`, this holds
exactly when every simple root of the pinning takes value $1$ on
`D.torusPoint a`.

The based root datum identification sends these simple roots to the simple
coroots of $P$. Thus the condition is $a(P.\mathrm{coroot}(i))=1$ for each
simple $i$. By $f(e_i)=P.\mathrm{coroot}(i)$ and `EndoscopicPair.basis_ext`,
this is equivalent to $a\circ f=1$ on $N$. Hence the centre is precisely
$J(\ker(\operatorname{adjointMap}(f)))$. Finally, `D.isDualRootHom` gives
$$
  j(a)U_i(r)j(a)^{-1}=U_i\bigl(a(f(e_i))r\bigr)
$$
by the same substitution for the simple coroot.
