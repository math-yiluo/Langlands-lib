# Counting elliptic representatives by their dual subgroups

The theorem `Langlands.Stabilization.Descent.ellipticParameters` proves
`Langlands.Stabilization.Descent.EllipticParametersStatement`, the matrix
criterion for the finiteness in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.3.3 (3), pp. 61–62, as used in
vol. 2, VI.6.5, sum (3), p. 709. The proof is a direct matrix argument;
it does not follow the route of the book.

## Finitely many dual subgroups

First choose a basis of simultaneous eigenvectors of all the $s_i$
(the private lemma `pattern`). The spanning result
`Langlands.joint_eigenspaces_span` applies because each $s_i$ is
semisimple (the field `semisimple` of `EndoscopicDatum`) and the $s_i$
commute pairwise. A linearly independent subset of the joint eigenvectors
that spans the whole space is a basis. For a basis vector indexed by $k$
let $\chi_k(i)$ be the eigenvalue of $s_i$. In this basis $s_i$ is
diagonal, so a matrix $g$ commutes with $s_i$ precisely when

$$g_{kl}=0\quad\text{whenever}\quad \chi_k(i)\ne\chi_l(i).$$

Thus the centralizer of $s_i$ depends only on the relation
$\{(k,l) : \chi_k(i)=\chi_l(i)\}$ on the finite basis, and there are
finitely many such relations. By the field `dual_eq`, the dual subgroup
$\widehat G'_i$ is the identity component of the centralizer of $s_i$ in
the ambient dual group. Hence $\widehat G'_i$ also depends only on this
relation, and the range of $i\mapsto\widehat G'_i$ is finite
(`finite_duals`).

## Finite fibres

Now fix $i$ and restrict to the indices $j$ with
$\widehat G'_j=\widehat G'_i=:P$. Write $A$ for the automorphism group
`aut` of $D_i$, $C$ for the subgroup of matrices $g$ such that $(g,1)$
centralizes the entire endoscopic L-subgroup `group` of $D_i$, and $Z$
for `fixedG`.

Let $r_j=s_j s_i^{-1}$ (the lemma `ratio`). It belongs to the ambient
dual group because $s_i$ and $s_j$ lie in the same twisted coset
$\widehat G\theta$ (the field `s_mem`). Both $s_i$ and $s_j$ commute
with $P$, since $P$ lies in the centralizers of both. Over any $w\in W$
the lift hypothesis gives an element $x$ of the L-subgroup of $D_i$ over
$w$ whose matrix commutes with $r_j$. Every other element $y$ over $w$
satisfies $y_1x_1^{-1}\in P$, so its matrix also commutes with $r_j$.
Hence $r_j\in C$. Finally $r_j$ lies in the ambient dual group,
normalizes the L-subgroup of $D_i$ because it centralizes it, and
commutes with $s_i$. So it is a self-equivalence of $D_i$ with trivial
central factor, that is $r_j\in A$.

The barred automorphism index `barredAutOrder` is the relative index of
$PZ$ in $A$, which is nonzero by hypothesis. Intersecting with $C$ gives a nonzero relative
index of $(PZ)\cap C$ in $A\cap C$. Since $Z\subset C$ and $P$
centralizes $Z$ (because $Z$ lies in the centre of the ambient dual
group), we have

$$(PZ)\cap C=(P\cap C)Z,\qquad
[(P\cap C)Z:Z]=[P\cap C:(P\cap C)\cap Z].$$

Here $P\cap C$ is `fixedH`, and the latter index is the barred centre
order `barredCentreOrder`. It is positive by
`Langlands.Stabilization.Coefficient.deltaFacts` for the given global
realization `GlobalData` of $D_i$. Consequently the coset space of
$Z\cap A\cap C$ in $A\cap C$ is finite (`finite_centralizer`).

Sending $j$ to the coset of $r_j^{-1}$ is injective, since equality of
the cosets of $r_j^{-1}$ and $r_k^{-1}$ gives $r_jr_k^{-1}=s_j s_k^{-1}\in Z$,
and then $j=k$ by the separation hypothesis. Each fibre of
$j\mapsto\widehat G'_j$ is therefore finite. Together with the finiteness
of the range this proves that the index set is finite.
