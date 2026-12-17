# Testing perverse weight estimates in degree zero

For the middle perverse structure on bounded constructible complexes,
`PerverseWeightCriterion` expresses two properties of a family $P_w$ of
weight bounds. For all real $w$ and complexes $K$ it requires

$$
P_w(K) \quad\Longleftrightarrow\quad
\forall i\in\mathbf Z,\ P_{w+i}({}^pH^i K).
$$

It also requires that $P_w(K)$ imply $P_w({}^p\tau_{\le n}K)$ and
$P_w({}^p\tau_{\ge n}K)$ for every integer $n$.

`PerverseWeightBoundsStatement` takes a separated scheme of finite type
over a finite field, an invertible prime $\ell$ and an embedding
$\iota:\overline{\mathbf Q}_\ell\hookrightarrow\mathbf C$.
It gives two independent equivalences.

* For `ArithmeticWeightLE` the criterion is equivalent to preservation
  of the upper bound by ${}^p\tau_{\ge 0}$ on complexes in ${}^pD^{\le 0}$.
* For `ArithmeticWeightGE` the criterion is equivalent to preservation
  of the lower bound by ${}^p\tau_{\le 0}$ on complexes in ${}^pD^{\ge 0}$.

Each preservation assertion ranges over all real bounds and all complexes
in the indicated subcategory. In each case the specified truncation
extracts the degree-zero perverse cohomology.

This reduction isolates the induction in Beilinson, Bernstein and Deligne,
*Faisceaux pervers*, Astérisque 100 (1982), Theorem 5.4.1, printed p. 141.
For upper bounds one descends from the highest possible perverse degree.
The lower bound has the reverse induction. Closure under extensions gives
the implication from the graded bounds to the bound on the complex and
its truncations. The statement leaves the two degree-zero estimates as
separate mathematical conditions.
