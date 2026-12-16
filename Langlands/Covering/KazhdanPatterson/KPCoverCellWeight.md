# Evaluation of projected genuine discrete weights

For an auxiliary place $v$ among the selected finite places $V$, `cellTarget` is the character lift from the chosen genuine object to the linear principal series specified by the tuple $z_v$ in completion coordinates. `cellMass` is the order of the local group of $n$th roots of unity times the Haar mass of the lift of the singleton Levi congruence subgroup. `CoverCellValues` requires the genuine projection trace on the image of `coverFixedType` under `cellModel` at each auxiliary place. This trace is `cellMass` on the lift condition and zero otherwise. Under the hypotheses of `finite_coverFixedType` these images are finite.

`traceWeight_cells` treats a genuine discrete summand $X$ of the decomposition with `TraceWeightFactor` given by an integrated representation of the prescribed unitary type at infinity. Assume the selected tests are bi-invariant at the indicated levels and satisfy `CoverCellValues` on $U\subseteq V$. The discrete trace weight vanishes unless $X$ belongs to `coverFixedType` and every auxiliary model satisfies `cellTarget`. When both conditions hold the weight equals
$$
\left(\prod_{v\in U}|\mu_n(K_v)|\,\mu_v(\widetilde I_v)\right)
\left(\prod_{v\in V\setminus U}\Theta_{X,v}(f_v)\right)
\operatorname{tr}(Z(g)).
$$
Here $\widetilde I_v$ denotes the lifted subgroup and $Z(g)$ is the integrated operator at infinity.

For a different label the factorization already gives zero. For the selected label, `cellModel_weight` evaluates the product on the chosen models. If this product of finite traces is nonzero, bi-invariance forces all level conditions by `kpFixed_of_distribution_ne_zero`. Thus the projection values on the local images suffice, and `kpCellProduct` evaluates the product by splitting off the auxiliary factors.
