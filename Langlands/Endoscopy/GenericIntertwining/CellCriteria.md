# Factor-closed subgroups and open product cells

Let $H$ be a group with subgroups $A$, $B$ and $G$. Call $G$ *factor closed*
for $(A,B)$ (`FactorClosed G A B`) when $a\in A$, $b\in B$ and $ab\in G$ imply
$a\in G$. Then also $b=a^{-1}(ab)\in G$ (`FactorClosed.right_mem`).

This module transfers three facts from $H$ to such a subgroup $G$. They are
the facts that the abstract intertwining interface asks of a parabolic
subgroup and of its open Bruhat cell.

## Fixed points

`factorClosed_of_fixed` gives the main source of factor-closed subgroups.
Let $\theta$ be an endomorphism of $H$ with $\theta(A)\subseteq A$ and
$\theta(B)\subseteq B$, let $A\cap B=1$, and let $C$ be a subgroup containing
$B$. If $G=\{g\in C:\theta(g)=g\}$, then $G$ is factor closed for $(A,B)$.
Indeed $ab=\theta(a)\theta(b)$ gives
$a^{-1}\theta(a)=b\,\theta(b)^{-1}\in A\cap B=1$, and $a=(ab)b^{-1}\in C$.

For a classical group $G=\{g:{}^tgJg=J\}$ inside $\mathrm{GL}_N$, the map
$\theta(g)=J^{-1}\,{}^tg^{-1}J$ is such an endomorphism for the block
subgroups of a self-dual block shape.

## Semidirect decompositions and the Levi projection

For a semidirect decomposition $P=M\ltimes N$ in $H$
(`Aubert.General.IsSemidirectDecomposition P M N`) and $G$ factor closed for
$(M,N)$, `semidirect_comap` proves that the pullbacks of $P$, $M$ and $N$
along the inclusion $G\to H$ form a semidirect decomposition of
$P\cap G$. The pullback of $N$ is normalized by that of $P$. The two factors
meet trivially because $M\cap N=1$. Every $p=mu\in P\cap G$ has
$m,u\in G$ by factor closedness.

`projection_comap_val` proves that the Levi projection of this restricted
decomposition is the restriction of the ambient Levi projection. So
`continuous_projection_comap` deduces the continuity of the restricted
projection from the continuity of $p\mapsto m$ on $P$ with values in $H$.

## Open product cells

`isOpenEmbedding_mul_comap` takes a topological group $H$ and subgroups $A$, $B$
with $A\cap B=1$, and $G$ factor closed for $(A,B)$. Suppose that every
neighbourhood of $1$ in $H$ contains an open subgroup $K$ with
$K\subseteq (K\cap A)(K\cap B)$. Then multiplication

$$ (A\cap G)\times(B\cap G)\to G,\qquad (a,b)\mapsto ab $$

is an open embedding. Injectivity follows from $A\cap B=1$. For openness,
take $(p,v)$ and a neighbourhood of it of the form $W_1\times W_2$. Choose $K$
with $pK\subseteq W_1$ and $Kv\subseteq W_2$. For $g\in G$ with
$p^{-1}gv^{-1}\in K$, write $p^{-1}gv^{-1}=ab$ with $a\in K\cap A$ and
$b\in K\cap B$. Then $g=(pa)(bv)$, and factor closedness puts $pa$ and $bv$
in $G$. So the image of the neighbourhood contains the neighbourhood
$p\,K\,v\cap G$ of $pv$.

`isOpenEmbedding_conj_cell` rewrites such a cell through a representative $w$.
If $D=wVw^{-1}$ and $(p,v)\mapsto pv$ is an open embedding $P\times V\to K$,
then $(p,n)\mapsto p\,w^{-1}n$ is an open embedding $P\times D\to K$. This is
the form $P\,w^{-1}D$ of the open Bruhat cell attached to a `JacquetCell`
with long element $w$ and domain $D$. The proof composes the homeomorphism $n\mapsto w^{-1}nw$ from $D$ to $V$ with
right multiplication by $w^{-1}$.

## Source

The open Bruhat cell enters Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, through the Jacquet integral of §1.8 and Appendix D. The
fixed-point argument for classical groups is standard. The present
formulation through factor-closed subgroups is internal to the Library.
