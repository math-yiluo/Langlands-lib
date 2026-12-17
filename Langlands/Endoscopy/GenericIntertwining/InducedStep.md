# Inducing an intertwiner from a larger Levi

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, §2.3, pp. 41–42, reduce a step between two parabolics to an intertwiner in a larger Levi. The Jacquet integral and local coefficient conventions are those of §§1.8 and 2.1, pp. 27 and 36. This module gives the normalized induction construction and a conditional transfer of the functional equation for one such step.

## The models

Let $G$ be a locally compact nonarchimedean group. `OuterParabolic` records a semidirect decomposition $Q=LU$ with closed $L,U$, continuous projection to $L$ and unimodular $U$. A `Refinement` records a semidirect decomposition $P=MN$ with $P\le Q$, $M\le L$, closed unimodular $N$, the decomposition of $P\cap L$ with Levi $M$ and radical $N\cap L$, and the actual set product $N=(L\cap N)U$. The constructions apply to such subgroups regardless of maximality. They use second countability of $G$ for the comparison of Haar moduli. The group and the carriers of the smooth complex representations have independent universes $u,v$.

For a smooth $M$-representation $A$, `direct` is normalized smooth induction to $G$ and `inside` is normalized smooth induction to $L$ from $P\cap L$. Write $c$ for `OuterParabolic.half`, the positive square root of the Haar modulus of the conjugation action on $U$, restricted to $L$. `expand` applies `NestedInduction.equiv` with the half-modulus product proved by `NestedParabolic.halfCharacterProduct` from the radical decomposition. Evaluation at $x\in G$ gives `slice`, the inner section

$$
  f_x(l)=c(l)^{-1} f(lx).
$$

In particular $f_x(1)=f(x)$. Every inner section occurs at $x=1$ by surjectivity of evaluation in the outer normalized induction and the inverse of `expand`.

## Operator and functional

Take two refinements $S,T$ of the same $Q$ and smooth representations $A,B$ of their respective Levis. `Refinement.induce` sends an $L$-intertwiner $J$ between the inner inductions to the $G$-intertwiner between the direct inductions obtained by conjugating the outer induction of $J$ by the expansion maps. Cancelling the target expansion with its inverse proves `slice_induce`,

$$
  (\operatorname{induce}(J)f)_x=J(f_x).
$$

Thus the ambient value at $x$ is $J(f_x)(1)$. These identities prove preservation of composition and complex scalar multiplication by evaluating at every $x$. Surjectivity at $1$ proves injectivity on intertwining maps.

`IsOuterJacquet w χ μ Ω Λ` requires absolute convergence and the equality

$$
 \Lambda(f)=\int_Y\Omega(f_{w^{-1}y})\,\chi(y)^{-1}\,d\mu(y)
$$

for every direct section. Here $Y$ is an actual subgroup of $G$ with a specified measurable space, measure and character, and $w$ is the representative used for the **outer** Jacquet integral. For source and target with this same outer data, `localCoefficient_induce` transfers $C\,\Omega'(J\phi)=\Omega(\phi)$ for all inner sections to

$$
 C\,\Lambda'(\operatorname{induce}(J)f)=\Lambda(f).
$$

The proof moves the scalar inside the integral and applies `slice_induce` and the inner equality pointwise. This argument allows continued inner functionals. It assumes the two outer formulas in a common convergence region. Identifying the induced operator with a specific Weyl integral, factoring the original Jacquet integrals, choosing the root measures and extending the identity by continuation are separate comparisons. This transfer does not assert existence of the coefficient or a generic tempered classification.
