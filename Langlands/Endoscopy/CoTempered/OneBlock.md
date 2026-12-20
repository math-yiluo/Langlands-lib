# Evaluating the one-block Levi

`Langlands.Endoscopy.CoTempered.OneBlockStatement` is a change-of-coordinates statement for the normalized self-intertwiner of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.10, pp. 30–33, and the maximal parabolic in §6.3, pp. 106–108. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. The coordinate calculation arises from using the finite tensor product in [LocalIntertwining](../Classification/LocalIntertwining.md) for all parabolics and the binary tensor product for a maximal parabolic.

## Transport of a parabolic model

Let $e:M\simeq N$ be an isomorphism of topological groups and $T:\pi\simeq\sigma\circ e$ an equivalence of complex representations. In `ParabolicModel.reindex`, the projection to the Levi is composed with $e$ and its section is precomposed with $e^{-1}$. The subgroup $P$, the half modulus and the representative in the ambient group are unchanged. In `Lift.reindex` a Weyl action $w$ on $M$ becomes $ewe^{-1}$. Thus the same linear map $T$ also intertwines the two translated inducing actions, as expressed by `translated`.

The map `indReindex` acts on induced sections by $(Ff)(g)=T(f(g))$. Write $F_w$ for the analogous map on the translated sections. For a normalized intertwiner $J$ and paired extension $E$, `Operator.reindex` uses $F_w J F^{-1}$ on sections and $T E T^{-1}$ on the translated inducing space. In particular the pairing normalization is included exactly once.

## Evaluation and the three identities

Take a local packet table with transfers and operators $R$, a presentation $p$ with $p.t=1$, and $j\in\operatorname{Fin}(p.t)$. `blockLevi` evaluates the GL tuple at $j$ and fixes the residual group. For a class $c$ in the support of the residual packet, `blockTensor` identifies the finite GL tensor times the residual space with the binary tensor in `blockRep`. On pure tensors it sends $(\bigotimes_k v_k)\otimes u$ to $v_j\otimes u$. Both evaluations use the unique index, independently of how the equality $p.t=1$ was obtained.

For any word $z$ write $A$ for `R.blockOp p h j z c`, $F$ for `R.blockInd p h j c` and $T$ for `R.blockTensor p h j c`. Let $J,E,S$ denote the normalized map, the paired extension and the self-map in `R.op p z c`. The statement requires all three identities

$$
(A.\mathrm{normalized}(Ff))(g)=T((Jf)(g)),\qquad
A.\mathrm{extension}(Tv)=T(Ev),\qquad
A.\mathrm{selfMap}(Ff)=F(Sf).
$$

These apply to the transported operator. Identifying a separately specified analytic normalization or changing the Weyl representative requires additional information. No scalar relation, irreducibility of the induction or packet comparison enters this change of coordinates.
