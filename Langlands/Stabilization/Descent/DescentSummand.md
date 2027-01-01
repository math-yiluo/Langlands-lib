# The two evaluations at one admissible triple

`DescentSummandStatement` separates the two sides of the calculation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.5.8 (4), p. 830, and VII.5.9, pp. 830–832. This separation is needed
at the maximal datum in VII.9.7, pp. 931–932, where the replacement by
VII.5.9 (1) is unavailable.

Fix the torus expansion, a parent pair, a comparison `B`, an admissible triple `z` and a parent
quotient test `f`. The formula itself needs no additional normalization of the parent.
Write $h=B.π(z)$, $w=|W_h|$, $C=B.Y.C$, and $m$ for the order of the
**child** chamber stabilizer. Let $T_z(f)$ denote the full `contribution`,
including the outer order and the two factors of the child weight.
For every relevant local profile $x$ use exactly the index
$j_x$ of `z` under `B.rows h x`. The first expression is

$$
 I_z=C\tau_h^{-1}w\sum_x c[x]\,\Delta_x(j_x)\,U_h(f_x),
$$

where $U_h$ is the unipotent functional of `B.Y.o h`. This is
`DescentSummand.invariant`, one term of the local expansion.

Let `R` present any nonstandard triple over the given field and set of
places. Evaluate its two charts on group tests $g,k$ in the fixed measures
`R.D.dg` and `R.D.dh`. Write the results as $a,b$, respectively. `Tests`
requires two separate calculations.

* `Germ.Laws` specifies a distribution supported on the first germ whose
  evaluation on group tests is the first chart value. Pullback from the
  descended stable quotient gives $\tau_h^{-1}U_h$. The coefficients and
  transfer factors split into products over the places. Near the germ the
  two evaluations are finite sums of products, with local factors related
  by the weighted sum over relevant local choices on p. 832.
* `Cover` uses the coefficient regularity, child Tamagawa number, Weyl
  identification, component diagram and projection in `DescentCorrection.Covering`.
  For a common split covolume $v$ the prescribed constant is
  $C=d^{-1}\tau v^{-1}n^{-1}s$ in the notation of `DescentScalar`. The
  child stable unipotent evaluation of the transferred and descended test
  divided by its central Tamagawa number must equal $v^{-1}b$.

Assume the component, fixed component, auxiliary distribution and scalar
statements `DescentComponentsStatement`, `DescentFixedStatement`,
`DescentXiStatement` and `DescentScalarStatement`. Then `Values` gives

$$
 m^{-2}T_z(f)=Cwb,\qquad I_z=Cwa.
$$

The first power of $m$ in $T_z$ comes from the child weight. The second
comes from the positive power in the auxiliary distribution of VII.3.2,
p. 789. The reciprocal expression on pp. 828–830 therefore uses the displayed
adjustment. When $m=1$, the difference of the unadjusted terms is $Cw(b-a)$,
with the order of subtraction of VII.9.7 (2), p. 932.

The first conclusion takes the two tests independently. The second specializes
to a `Presentations.Row` with the earlier `Covering` and `Product.Laws`.
Neither conclusion asserts equality of the chart values or vanishing of a sum
of component corrections.
