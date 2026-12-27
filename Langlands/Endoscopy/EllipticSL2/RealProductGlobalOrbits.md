# Jordan coefficients from regular global samples

Use `Arithmetic.Row d W` of `RealProductGlobalRows`, with a nonempty finite selection of real elliptic places and open finite coordinate condition $W$. For any test family $Y$, take factors $E(y,u)$ satisfying `FiniteContinuous`. The row `coupled` multiplies $E(y,u)$ by a real row at the projection of the **same** global point $u$. Use the same finite factors on both sides.

Take distinct central real tuples $z_j$, measures $A_{j,i,b_i}$ on the two Jordan orbits at each component, ambient Haar measures $\mu_i$, torus measures $dt_i$, scalars $L_i$ and pinning parameters $t_i$. Let $K_i$ be the local factor `factors μ dt L t i` and $s_{j,i,b_i}$ the scale of the Jordan measure. For each $y$ the desired source distribution has coefficients $p_y(j,b)$ on the Jordan products, and the target distribution has coefficients $c_y(j)$ on the evaluations at $z_j$.

`coupled_orbital_iff` gives precisely two requirements for simultaneous interpolation.

1. For every finite test $y$, index $j$ and sign pattern $b$,
   $$p_y(j,b)=c_y(j)\prod_i\frac{\operatorname{sign}(b_i)K_i}{s_{j,i,b_i}}.$$
2. For each $j$, the function $y\mapsto c_y(j)$ is interpolated by the finite rows $E(y,u)$.

`testTransfer_regular` identifies each sampled product with the evaluation of one transferred test. `paired_products_iff` then gives the finite criterion and an identity of source functionals. Substituting `transfer_distribution` and using `orbitalSum_injective` for the measured products gives the coefficient formula.

## Change of presentation

`coupled_lifted_iff` allows any product of presentations in the sense of `RealConeLift`. Suppose that the lifted source rows are the regular rows multiplied by the presentation weights of the chosen sample lifts. The same two requirements hold with $c_y(j)$ multiplied in the **first** formula by the product weight of the prescribed lift of $z_j$.

Indeed `coupled_equiv_iff` changes the real tests by an equivalence and cancels a nonzero multiplier on each sampled row, even where the finite factor vanishes. Apply `read_transport` to compute the values at the prescribed lifts. Their weights are constant in $y$ and nonzero, so `factor_unit_iff` removes them from the second requirement by the finite relation criterion `Interpolates.iff_relations`.

These statements concern the sampled real orbital sums coupled to the specified finite factors. They leave the choice and verification of these finite factors explicit.
