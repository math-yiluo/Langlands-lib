# Outside action on induction through a refinement

This internal calculation concerns the first condition in
`ComponentEuler.InducedModels`. The motivating setting is the single-piece
case in AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Appendix B, Proposition B.3.2(2a)
and §§B.4–B.5.

Let $P\subset K$ have a continuous projection $p$ to $K'$ with continuous
homomorphic section, and let $\chi$ be the outer normalizing character on
$K'$. For a subgroup $H\subset K'$ and a coefficient $\xi$ of $H$, the
refinement is $Q=p^{-1}(H)\subset P\subset K$. `directCoefficient` is
the pullback of $\chi|_H\otimes\xi$ to $Q$. In particular the outer
normalization remains part of the direct coefficient.

`InductionChart.flatten` identifies induction from $P$ with coefficient
$(\chi\otimes\operatorname{Ind}_H^{K'}\xi)\circ p$ with induction of the
direct coefficient from $Q$. It first moves the character inside the inner
induction and then uses `smoothSplitStagesEquiv` in reverse. The result
at $x$ is $f(x)(1)$ since the character takes value one at the identity.
This formula is independent of the section.

Suppose the inner outside action $A$ satisfies $(Af)(1)=B(f(1))$.
`matches_of_direct` starts with an equivalence $q$ to direct induction
under which the operator $T$ satisfies

$$
(qTv)(x)=B((qv)(\epsilon x\epsilon)).
$$

Applying `flatten` to both sides of the desired iterated identity reduces
it to these two hypotheses. For a stable term of the Levi complex,
`matches_term_of_direct` obtains the inner identity from `termTransport_eval`
with $B$ equal to `valueMap`, the action induced by the Levi involution on
Jacquet coinvariants. This proves the iterated model condition for each
longest piece once its direct equivalence and displayed identity are given.
The module does not construct the geometric filtration.
