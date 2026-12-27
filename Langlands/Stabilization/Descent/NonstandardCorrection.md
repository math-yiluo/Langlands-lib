# The contribution of the unique maximal term

`NonstandardCorrectionStatement` isolates the calculation in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.9.7, pp. 931–932. Fix a family of presentations, a
global triple $T$ with good places $V$, and an auxiliary exceptional
parameter $z$ as in `NonstandardDefect`. Assume that $N(T)$ equals
the simply connected dimension of the auxiliary triplet and that
VI.5.6 holds in these presentations for all triples of smaller bound.

`Auxiliary.Smaller` gives the finite collection of contributions
besides the maximal one, with descended test pairs for each test $t$
of the auxiliary triplet. Their bounds are strictly smaller than the
auxiliary dimension. The integers $w_j$ stand for the Weyl orders
$|W^{\bar H}|$. For $p=(\mu,\omega)$ in the normalized fibre, write
$d_p=|W(\mu)|$, $a_p=|\operatorname{Fix}(p)|$ and let $C$ be the
nonzero auxiliary constant. For side $i=1,2$ let $s_{ij}$ be the
evaluation in contribution $j$ and $m_i$ the evaluation of the
maximal term, all using the Haar coordinates of the presentations.
`Smaller.total` evaluates

$$
B_i(p,t)=(d_p a_p)^{-1}
  \left(\sum_j C w_j s_{ij}(t)+C d_p m_i(t)\right).
$$

Two expansion hypotheses are used.

* `endoscopic` identifies the parameter coefficient $A^{\mathcal E}$
  on $t$ with the fibre average of $B_2(p,t)$, using VII.5.1 (6)
  and VII.5.8 (4), pp. 814 and 830.
* `invariant` identifies the invariant coefficient on $t$ with
  $B_1(p,t)$ for every such $p$. This is the calculation after the
  formal substitution, through VII.8.4 (1), p. 919.

Under `CentreCompatibility` these hypotheses imply `Corrected`, with
the extra term exactly $C(m_2(t)-m_1(t))$. The expansion hypotheses
include the separation of one maximal term and the choice of its
order $d_p$. Justifying the geometric expansions, their indexing and
these order identifications remains separate from this calculation.

With rational and endoscopic localization, `ExceptionalVI54Statement`,
finite slices on both sides and `Lifts`, the discrepancy vanishes
on all tests and the original triple satisfies tensor correspondence.
The spectral stabilization of the twisted trace formula supplies
`ExceptionalVI54Statement` in X.8.5 (1), p. 1247.
