# Conjugation limits at a parabolic subgroup

Let $G$ be a connected reductive group over a topological field $F$, equipped on rational points with the affine evaluation topology. Let $\chi$ be a cocharacter, let $\pi\in F^\times$ satisfy $\pi^n\to 0$, and write $D=\chi(\pi)$. Only continuity of the ring operations is assumed. The compactness argument also uses the Hausdorff property of $F$.

These are auxiliary facts for detecting the parabolic in the realization of the Bernstein quotient. They follow from the dynamic description of a parabolic and the matrix description of its weights.

## Convergence for an individual point

`exists_tendsto_conj_parabolic` proves that for $p\in P(\chi)(F)$ the sequence $D^npD^{-n}$ converges to a point of $Z(\chi)(F)$. Take $m$ to be `Dynamic.limit` of $p$. By `Dynamic.limit_mem_centralizer` and `Dynamic.mul_inv_limit_mem_unipotent` we have $m\in Z(\chi)(F)$ and $p m^{-1}\in U(\chi)(F)$. Apply `tendsto_cocharPoint_pow_conj` from `BruhatTits.Unipotent.CocharacterContraction` to this fixed unipotent point. The conjugates tend to the identity. Multiplication on the right by $m$ gives the desired limit because $m$ commutes with $D$.

## Detection by compact sets

`exists_mem_parabolic_of_compact_conj` assumes that $B,K\subseteq G(F)$ are compact and that for each sufficiently large $n$ some $x\in B$ has $y=D^nxD^{-n}\in K$. The conclusion is $B\cap P(\chi)(F)\ne\varnothing$.

Use `affineLinearEmbeddingStatement` and change basis to make the image of $\chi$ diagonal with weights $e_i$. The rational matrix entries are continuous by functoriality of the evaluation topology and the general linear point homeomorphism. For $e_i<e_j$, conjugating back from $y$ gives

$$
x_{ij}=(\pi^n)^{e_j-e_i}y_{ij}.
$$

Suppose every $x\in B$ had a nonzero entry of this kind. At $(0,x,y)$ the two continuous functions $x_{ij}$ and $t^{e_j-e_i}y_{ij}$ would differ for some such pair of indices. They would still differ in a neighborhood. Applying `IsCompact.eventually_forall_of_forall_eventually` to $B\times K$ gives one neighborhood of zero in which, for every pair of points, some equality fails. Taking $t=\pi^n$ contradicts the hypothesis. Thus the entries of negative weight vanish simultaneously at some $x\in B$. The block criterion `Dynamic.mem_parabolic_iff_of_diagonal` for a closed immersion gives the conclusion.
