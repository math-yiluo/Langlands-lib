# From a standard integral to the reordering arrow

AGIKMS, *Local intertwining relations and co-tempered A-packets*, §6.4,
pp. 111–112 (arXiv:2410.13504v3), uses the normalized operator for the
reordering $w_2$ on its convergence domain. The selected standard module
in Theorem 6.5.1 uses the same map. This module relates its integral to
the common-Levi convention of `Plancherel.StandardIntertwining.HasIntegral`.

Let $D,E$ be the source and target parabolics and write $w$ for the lift.
The pullback $Q=w^{-1} E w$ has the same Levi as $D$. `StandardIntegral`
contains a common-Levi operator with the standard integral formula on all
sections, a locally finite Borel measure positive on nonempty open sets,
and unimodularity of the two source-side radicals $N_D$ and $N_Q$.
The convergence and representation of the integral are hypotheses. The
integral field uses the convention of `continuedFamily_spec` in
`Langlands.Representation.Plancherel.DynamicCommonLeviContinuation`.

`sameLevi` applies `normalizedInductionLeviEquiv` at source and target.
This moves the half-modulus from the Levi to the full parabolic without
changing section values. `weyl` follows this operation by left translation.
Conjugation by $w$ gives the homeomorphism `chart`

$$
(N_D\cap N_Q)\backslash N_Q \longrightarrow
(wN_Dw^{-1}\cap N_E)\backslash N_E.
$$

`measure` is exactly the pushforward. Positivity follows by continuity
and surjectivity. Local finiteness follows by transporting a finite open
neighborhood along the inverse homeomorphism. For `realizes`, the
integrand on the target quotient is the original integrand at $w^{-1}g$
composed with the inverse chart. On a representative $y\in N_E$ its value
is $f((w^{-1}yw)w^{-1}g)=f(w^{-1}yg)$. Change of variables for smooth weak
integrals now gives the required vector on the target.

If the same-Levi normalization multiplies the integral by $c$ and the
translation contributes $\kappa$, `normalized` gives $\kappa c$ times
`weyl`. Here $c$ denotes only the local multiplier of the reordering
integral. `SortedModel.Refined.standard_reordering` uses this formula,
the integral transport, and `compact_reordering` to obtain the marked
reordering condition. This last step assumes both multipliers nonzero,
the flag condition, closedness of the fine Levi, and identification of
the compact arrow with the given normalized operator. No comparison of
two independently chosen measures is implicit in the construction.
