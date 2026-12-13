# Laurent continuation from the simple integrals

`unramifiedPolynomialReduction` proves the implication
`UnramifiedPolynomialReduction` for arbitrary rational Borel and root models.
The argument follows the rank-one calculation and multiplication of standard
integrals in Casselman, *The unramified principal series of p-adic groups I.
The spherical function* (1980), §3, printed pp. 397–399 (Theorem 3.1 and
Lemma 3.2), with compact conventions from §1, pp. 390–392. The finite Laurent
rows and extension across exceptional characters use the following additional
arguments.

* `UnramifiedBallSummation` sums the spherical integral by height using the
  simple root ball and modulus assumptions. `UnramifiedSimpleRegularization`
  subtracts a multiple of the spherical vector. `unramifiedSimpleCellIntegral`
  supplies the finite expansion on the remainder. Clearing the spherical
  factor gives a linear functional at every character. The identity principle
  along exponential twists extends its Borel covariance from the convergence
  region. `UnramifiedLaurentRows` converts Laurent dependence on flat sections
  to one finite row on each open level.
* `UnramifiedSimpleOperator` makes these functionals into simple operators and
  checks independence of compact lift. `UnramifiedIntegralProduct` uses the
  radical decomposition and unimodularity to identify the product measure.
  Applying the shorter formula to the section of norms gives absolute
  convergence before Fubini. `UnramifiedOperatorComposition` composes rows
  and spherical numerators, inserts one denominator in the integral formula,
  and proves the identity case.

The Borel cocharacter provides a strictly positive lattice point. For a
nonidentity Weyl element $w$, choose a simple inversion $i$ of $w^{-1}$ and
let $l$ denote the index of the positive root $-w^{-1}\alpha_i$. Then
$t=s_i w$ has inversion set obtained by erasing $l$. Induct on its smaller
cardinality. The reflection formula and faithfulness give $s_i^2=1$.
The root $\alpha_l$ goes to $\alpha_i$ under $t$, so $i$ is outside the
inversions of $t^{-1}$. Coroot transport and `unramifiedRelativeWeylReflections`
identify the new parameter and rank-one kind. The compact representatives
from the chamber hypothesis and the simple operator supply the length increase
from $t$ back to $w$. When $w=1$, positivity gives the empty inversion set.
This concludes the induction without assuming uniqueness of generic
intertwiners or using a normalized family.

Source `casselman-1980-unramified-principal-series-spherical-function`, SHA-256
`60da50f9b423c9dec869196e01eefaf3c1745522795bdb0f0e3042db48c21cc1`.
