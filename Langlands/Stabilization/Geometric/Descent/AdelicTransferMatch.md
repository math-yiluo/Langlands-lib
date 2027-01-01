# Comparing the unipotent terms in one rational class

Arthur's *A stable trace formula I. General expansions*, (7.3), supplies the proper and residual terms used in `UnipotentTransferRows`. The calculation here gives sufficient conditions for comparing that finite expansion of the measured descendant in *A stable trace formula II. Global descent formulas*, (2.8), with the parameters in §6, (6.6)–(6.9). The partial assignment and its normalization are a way of expressing these conditions in the Library.

For a `Parameter.RationalTerm` $P$ the coefficient weight is
$$
 w_P=\tau(I)\tau(H)^{-1}|\operatorname{Out}(P.B.D)|^{-1}.
$$
At a rational class $z$, write $d_P(z,u)$ for the relative Hasse phase times $\theta_P\delta_P(u)$. Then `entry` is $w_P c_P(u)d_P(z,u)$ and `value_eq_finsum` distributes the scalars across the unipotent sum.

Given finite rows with coefficients $b_i$ and measured transfers $t_i$, an `Assignment` has a partial target $i\mapsto(j,u)$ and a scalar $s_i$ per row. It requires $b_it_i=0$ outside the domain. On the fibre over $(j,u)$ it requires
$$
 \sum_i b_is_i=w_{P_j}c_{P_j}(u),\qquad
 t_i=s_i d_{P_j}(z,u)\quad\text{when } b_i\ne 0.
$$
This allows several proper preimages of a label. The coefficient identity applies also to empty fibres. Multiplying by the common factor gives `Assignment.fibre`. To sum, the proof groups rows by the optional target and removes the zero contribution at `none`. The remaining function has finite support in the image of the rows. So do its restrictions to a fixed parameter and the sum over each parameter's unipotent indices, by injectivity and projection respectively. The summable sigma identity thus gives the two nested `finsum`s in `Assignment.sum` even when the parameter or unipotent types are infinite.

`AdelicParameters.HasAssignments` uses one presentation per rational class at each anchor admitting a bounded representative. The transfers are the measured `atLabel` values, including the rational component order and the line scalars. Apply `atLabel_transfer`, then `Assignment.sum` and `matches_iff`. The result `eventually_sum_of_assignments` follows by eventual existence of bounded representatives at nonzero weights and `AdelicParameters.sum`. It gives finite support and the elliptic mass formula for sufficiently large sets of places. It assumes simply connected derived group of the quotient, the measured label, noncentrality, smaller-group comparison, the parameter data (including transfer-factor descent and finite reference support), and the stated row identities. It does not construct the geometric matching.
