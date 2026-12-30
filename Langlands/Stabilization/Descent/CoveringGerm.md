# Stable germ support for the chart on the simply connected cover

`CoveringGermStatement` states a sufficient test condition for the first two clauses of [the local product calculation](DescentIndividual.md). This is a derived step for Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.5.9, pp. 831–832. It relates the nilpotent tensor of VI.5.6, pp. 698–699, to stable evaluation on tests of $\bar H_{\rm SC}$ near the identity. It uses the [local germ comparison](NonstandardGerm.md) associated with the matching near zero in VII.9.7, p. 932.

## Test condition

Let $D$ denote the nonstandard comparison for the pair of Lie algebras. `NearZero` at a place $v$ specifies a set $S_v$ of regular rows containing all rows at every sufficiently small value of a common parameter. The left orbital forms $I_{v,i}$ are sums over rational orbits, taken with the given local measures. `ZeroRows` for finitely many product tests $f_j$ with complex coefficients $b_j$ means

$$
 \sum_j b_j\prod_{v\in V} I_{v,i_v}(f_{j,v})=0
 \quad\text{for every } (i_v)\in\prod_{v\in V}S_v.
$$

Assuming the local comparison hypotheses and a compatible identification of nilpotent duals, the first conclusion gives $\sum_j b_j\langle x,f_j\rangle=0$ for every tensor $x$ of the first nilpotent duals. The pairing is the product of evaluations on pure tensors, extended linearly. The row condition concerns the sum and allows cancellation among its terms.

`Expands` requires that each group test $\phi$ whose stable orbital evaluations vanish eventually in the given filter $L$ admit such an expansion. More precisely, $\phi-\sum_j b_j g_j$ has zero exponential germ at every nilpotent tuple, where $g_j$ extends $f_j$ in the first chart. Existence of these expansions and their compatibility with the filter are hypotheses.

## Application of VI.5.6

`M.Below n` is the strict induction premise over global triples, with the bound of VI.5.8, pp. 703–704. For a row with induction bound below $n$ it gives a nilpotent tensor realizing the first chart. Write $A$ for the [stable unipotent coefficient](NonstandardExponential.md) evaluated on the ordinary quotient at the identity class, $s$ for the chosen lift of stable classes, and $c=\prod_v dg_v(K_v)$ for the product of masses of the chart reference compacts. Define $D_0=c\,A\circ s$. The conclusions are

$$
 D_0\in\operatorname{geometricAt}(L),\qquad
 D_0(\operatorname{cl}_{\rm st}(\operatorname{cl}_{\rm ord}\phi))
 =c\,A(\operatorname{cl}_{\rm ord}\phi).
$$

Thus the chart value factors through stable classes and annihilates the vanishing germs. The second equality is the input to [the change of measure and pullback](CoveringSpecialization.md) in VII.5.9, p. 832. The result does not prove the induction premise or the transfer comparison itself.
