# Concentrating height tests

Write $w=T(z-s)$, with $s,z\in\mathbb C^b$ and $T,K\in\mathbb R$.
The function `heightConcentration` is
$$
  C_f(z)=\exp\Big(K\sum_i w_i\Re s_i\Big)\prod_i f(w_i).
$$
It is normalized to one at $s$ whenever $f(0)=1$.
For the finite averages $f_n=$ `heightAverage` $n$ this holds for $n>0$.
For all $n$, `heightConcentration_mem` puts $C_{f_n}$ in `heightShiftAlgebra`.
Indeed, the exponential factor is a scalar times a height character, and
each coordinate factor belongs to the algebra by `heightAverage_mem` with
a shift supported at one coordinate.

By `tendsto_heightAverage` and finite product convergence these tests converge
pointwise to $C_f$ for $f=$ `dslope Complex.exp 0`, the entire extension of
$(e^u-1)/u$. With $D=$ `scaledHeightTilt` $s\ z\ T\ K$, the estimates are
$$
  |C_{f_n}(z)|\le e^D,\qquad
  (1+\|w\|_\infty)|C_f(z)|\le 3^b e^D.
$$
The first follows by multiplying `heightAverage_le` over the coordinates.
For the second, `exp_dslope_bound` supplies a factor $1+|w_i|$ for each
coordinate. Their product dominates $1+\|w\|_\infty$, including for $b=0$.
These are product estimates derived for height tests on vertical planes.
The choice of $K$ in `exists_scaledHeightTilt` controls the exponential
simultaneously on the approaching plane and its reflected permutations.
