# Three properties of the geometric filtration

These internal statements separate the inputs for `FacetToralDetectionStatement`
in `FacetToralApartment`. Write $K=F^{\rm sep}$ and let $L_d$ consist of
geometric Lie vectors $Y$ for which $\operatorname{Ad}(z)Y$ satisfies
`C.splitBound v d`. The chart writes $Y$ as a toral coordinate $X$ and
coefficients $y_a$ of the root vectors $E_a$.

* `FacetToralComponentsStatement` assumes the Waldspurger prime and rank
  bounds, a chart normalized by words, and membership of the integral toral
  lattice in $L_0$. It asks that $Y\in L_d$ be equivalent to
  $\operatorname{ord}(X(\chi))\ge d$ for all lattice characters $\chi$ and
  $y_aE_a\in L_d$ for every root. The toral assertion includes the converse
  bound on a toral vector in $L_d$. This is the component separation one
  expects from the action of the integral toral Lie algebra on the filtration.
* `FacetRootDepthRelationsStatement` keeps the prime and rank bounds and
  word normalization. If $L_d$ equals `SubsystemMotion.rootBound C q d` for
  all $d$, then $q_a+q_b\le 0$ for opposite roots, and $q_a+q_b\le q_c$
  whenever $\alpha_c=\alpha_a+\alpha_b$. These are the inequalities
  suggested by taking brackets of root vectors at their respective depths,
  including the toral bracket for opposite roots.
* `FacetRootDepthSumStatement` assumes only that $L_d$ is contained in
  `SubsystemMotion.rootBound C q d` at every depth. It asks for
  $0\le\sum_a q_a$. The sign arises by applying the inverse adjoint to
  the original chart basis. Each term of its determinant has valuation at
  least $\sum_a v(\alpha_a)-\sum_a q_a$. The original sum cancels in
  opposite pairs, and the adjoint determinant of a connected reductive
  group is one.

`FacetToralDetectionReductionStatement` states that these three properties
imply the detection criterion. The intermediate function `rootBound` and
the three numerical inequalities are taken from `FacetRootSlopes`, whose
`SubsystemMotion.exists_toral_of_root_inequalities` constructs the position
from such offsets. This module states the properties and the implication.
