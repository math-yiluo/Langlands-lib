# Parahoric restriction and induction in stages

For profinite groups with continuous homomorphisms $H\to L\to G$,
let `D` have factors $U,V$ in $G$ normalized by the image of $L$, and
`E` have factors $X,Y$ in $L$ normalized by the image of $H$. Write
$X',Y'$ for their images in $G$. In `Langlands.Parahoric.Pair`,
`D.stages E` has the composite Levi homomorphism and the two joins
$U\vee X'$ and $V\vee Y'$. By normalization their underlying sets are
$UX'$ and $Y'V$ (`stages_U`, `stages_V`).

Thus for the nested virtual Iwahori decompositions in Crisp–Meir–Onn,
arXiv:1607.04486v1, Observation 2.2(2), p. 6, these are the indicated
semidirect product subgroups. `stagesInd` gives the natural isomorphism of
Theorem 2.15(7), p. 10, on smooth complex representations. The comparison
uses just the normalization and continuity data, so also works without
a virtual decomposition. It does not assert that arbitrary pairs yield
virtual decompositions.

First `avg_res_val` transports a subgroup average through the inclusion
of a restriction image. On the ambient space the iterated projection is
therefore $e_{X'}e_{Y'}e_U e_V$. Since $Y'$ normalizes $U$, the two middle
averages can be interchanged by factoring the average over their join in
both orders. Combining adjacent factors then gives exactly
$e_{U\vee X'} e_{V\vee Y'}$ (`stages_project`). This never interchanges
$U$ and $V$, or $X'$ and $Y'$.

`stagesApp` forgets the intermediate image in a twice-restricted vector.
The projection identity proves membership and surjectivity. Underlying
vectors also give injectivity, equivariance and naturality, hence the
isomorphism `stagesRes`. Uniqueness of the right adjoint to this restriction
identifies the iterated induction with the single one. `stagesInd_apply`
computes the map on nested functions as $f\mapsto(g\mapsto f(g)(1))$ by
using the inverse restriction map on projected vectors, naturality of the
projection, and the evaluation formulas for both counits.
