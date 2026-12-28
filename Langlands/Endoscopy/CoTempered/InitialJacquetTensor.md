# Normalized Jacquet restriction on the residual tensor factor

`InitialJacquetTensorStatement` supplies the tensor comparison used when refining an ordered Jacquet module. It is a derived step toward the standard module calculation in AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124.

Let $X,Y$ be locally compact nonarchimedean groups, $G$ a group with topology, and $e:X\simeq G\times Y$ a multiplicative homeomorphism. Let $V\le X$ and $U\le Y$ be closed subgroups, normalized respectively by $L\le X$ and $M\le Y$. Fix multiplicative homeomorphisms $j:V\simeq U$ and $f:L\simeq G\times M$ satisfying
$$
e(v)=(1,j(v)),\qquad e(a)=(f(a)_1,f(a)_2)\quad(v\in V,\ a\in L),
$$
where subgroup elements are viewed in their ambient groups.

For smooth complex representations $\xi$ of $G$ and $A$ of $Y$, there is an isomorphism of smooth $L$-representations
$$
r_{V,L}\big(e^*(\xi\boxtimes A)\big)\simeq f^*\big(\xi\boxtimes r_{U,M}(A)\big),
\qquad [x\otimes y]\longmapsto x\otimes[y].
$$
Here $r$ takes coinvariants and twists the normalizing action by the inverse square root of the Haar modulus of conjugation on the indicated closed subgroup. This calculation requires no finite length, admissibility or irreducibility of either representation.
