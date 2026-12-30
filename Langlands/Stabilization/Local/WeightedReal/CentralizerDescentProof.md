# Induced vectors and the real chamber product

`LogGerms.centralizerDescent` proves `CentralizerDescentStatement`.
For split spaces $L\le A\le E$, write $p_A$ and $p_L$ for orthogonal
projection, identifying vectors of $A$ with their images in $E$ when
applying $p_L$. In the centralizer calculation the three spaces
$E,A,L$ model $\mathfrak a_{M_\eta},\mathfrak a_{L_\eta},
\mathfrak a_{\tilde L}$ respectively. The proof compares projection
to $L$ through the induced orbit at $A$ with direct projection to $L$.

## The induced vector

For each nonzero restriction $\alpha$ of $T$ to $A$, `OrdinarySelections`
selects the roots $x\in T$ with $p_A x\in\mathbb Z\alpha$, including
those with zero projection. It supplies ordinary descent on auxiliary
roots and equality of positive rational ray sums with the selected data
at both levels. These are exactly the hypotheses of the second part of
`Weighted.scaledRhoDescent`. Its individual coefficient identity gives

$$
\tau(\delta)=\sum_{x\in T,\ p_Ax=\delta}p_A\rho(x)
\qquad(\delta\in p_A(T)\setminus\{0\}).
$$

This is the finite deduction of II.1.8 (9) from the comparisons on integral
selections. The ordinary identities for the auxiliary groups remain inputs.

## Restriction to a smaller space

`restrictedRoot_nested` gives $p_L p_A=p_L$. Hence $p_Lx\ne 0$ implies
$p_Ax\ne 0$. In `through_roots` this proves that discarding zero at the
intermediate step preserves the set of nonzero restrictions to $L$.
For each $\beta\in L$ with $\beta\ne0$, the two coefficient sums agree by

$$
\sum_{\substack{\delta\in p_A(T)\setminus\{0\}\\p_L\delta=\beta}}
 p_L\tau(\delta)
 =\sum_{\substack{\delta\in p_A(T)\setminus\{0\}\\p_L\delta=\beta}}
   \sum_{x\in T,\ p_Ax=\delta}p_L\rho(x)
 =\sum_{x\in T,\ p_Lx=\beta}p_L\rho(x).
$$

The inclusion of $A$ is injective, so `rootsThrough` indexes the outer
sum once per distinct intermediate restriction. `through_vector` proves
the first equality by linearity and nested projection. `through_fibre`
uses `Finset.sum_fiberwise_eq_sum_filter` for the second. The resulting
filter keeps exactly the $x$ with $p_Lx=\beta$, even if the fibre is empty.
This regrouping implements the argument for II.1.7 (11) with scaled roots.

## Chambers and Levi values

For a given positive set $S$, `positive_restrictions` describes the
indices of the product in II.1.9. A nonzero restriction $\beta$ occurs
precisely when $\beta=q\alpha$ for some $\alpha\in p_L(S)$ and
$q\in\mathbb Q_{>0}$. Both routes therefore have the same index set.
`same_product` substitutes the coefficient equality in each factor of
`correctionFamily`, keeping the half spectral parameter $\Lambda/2$ and
the arbitrary base $b:L\to\mathbb R$ fixed.

At each regular height $H$, specialize to `expRootBase` at $H_L=p_LH$.
The entire chamber families agree, so applying `leviCorrection` gives
equal `centralizerLeviValue` functions for all ambient parameters $R,a,K$.
This proves the equality at projected heights used in V.6.2 (3). The
extension by continuity in II.1.7 (9)–(10) is a separate analytic question.

The formula numbers refer to C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016),
II.1.7, pp. 202–203 (9)–(11), II.1.8, pp. 207–208 (7)–(10),
II.1.9, pp. 209–210 (3) and the following product, and V.6.2, p. 567 (3).
