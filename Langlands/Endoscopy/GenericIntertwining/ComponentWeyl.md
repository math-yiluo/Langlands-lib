# Restriction of a Weyl integral and the local coefficient

AGIKMS (arXiv:2410.13504v3), §2.1, Lemmas 2.1.4–2.1.6, compare the local
coefficient with the connected coefficients. This module handles a Weyl
representative $w$ in an open subgroup $H$ containing both radicals $N,N'$.
The determinant-minus-one case requires the separate translation to such a
representative. The models are smooth and nonarchimedean.

`Component.partQuotient` identifies the left quotient
$(wNw^{-1}\cap N')\backslash N'$ with the one computed in $H$. It applies
the split quotient comparison to the canonical isomorphism of the two copies
of $N'$. The inverse and forward formulas on cosets are `partQuotient_symm_mk`
and `partQuotient_mk`. For weak integration, `leviSwap` identifies the two
ways of forming the intersection $M\cap H$. `restrict_integral` uses the
open subgroup equivalence on smooth duals to recover every test for the
restricted action from a test for the original action.

For a map $T$ intertwining the restricted Levi representation with $\sigma$,
`project_weyl_integral` first restricts the argument to $H$, then applies $T$
to the values of the section. It transports the representing vector using
smooth dual testing and pushes the measure through `partQuotient`. Thus
`project_weyl` proves
$$
\operatorname{project}_{wT}(Jf)=J_H(\operatorname{project}_T f)
$$
when the two operators realize the integrals for corresponding measures, the
Levi is closed and $\sigma$ is smooth. The proof identifies the two descended
integrands on each coset, then uses uniqueness of their weak integrals.

`coefficient_sum` assumes finite expansions of the source and target
functionals on these projections, of the form obtained in `ComponentJacquet`.
It applies the operator identity and the same connected coefficient equation
on each summand, then adds. This proves the full coefficient equation wherever
these hypotheses hold. The equality of connected coefficients across
conjugate constituents and analytic continuation beyond convergence are
separate requirements.
