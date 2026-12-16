# Congruence lifts from a compact filtration

`IsDeepFrameFiltration σ a c J` describes a separated compact additive
filtration stable under the involution $σ$, with symmetric unit $a$ and
$c+c=1$ in the scalar ring. For $x\in J_n$ and $y\in J_m$ it requires
both $cxy$ and $cxa^{-1}y$ to lie in $J_{n+m+1}$. Doubling the half
products gives `level`, the weighted congruence conditions at $J_0$.

The gain of one step is chosen to ensure the inverse conditions of
`HermitianCongruenceLift` by `IsSeparatedCompactFiltration.exists_inv_correction`.
For each distinguished vector, every vector on the same fiber differing from
it by an element of `frameCongruenceLattice a.val (J 0)` lifts to an isometry
in the corresponding congruence subgroup.

* In `lift_middle` apply the inverse correction lemma at $1$ to the deviation
  of the middle entry. Its inverse is congruent to $1$ as well.
* In `lift_first` the divisor is $2a+σ(v_1-1)a$. The perturbation belongs to
  $J_0$ by stability and symmetry. Write $b=ca^{-1}$ for the inverse of $2a$.
  Left and right products with the perturbation across $b$ improve precision,
  so the inverse is $b+bzb$ for some $z\in J_0$. For $i,j\in J_0$, the terms
  $ibj$ and $(ibz)bj$ both belong to $J_0$ by the weighted half product bound.
