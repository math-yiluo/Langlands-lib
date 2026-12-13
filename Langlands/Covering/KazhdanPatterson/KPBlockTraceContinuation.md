# Trace continuation for normalized induction of block twists

Fix a covered standard Levi, an admissible genuine representation $\tau$
of it and real block exponents $a_i$. Inflate $\prod_i |\det g_i|^{a_i}$
to the covered parabolic via its Levi projection. Denote the resulting
character `kpParabolicBlockPower` by $\chi$.

For a fixed test function and Haar measure,
`exists_kpBlockTwist_traceCoefficients` gives finitely supported coefficients
$c_p$ on the parabolic. For each endomorphism $u$ of $\mathbb C^\times$,
the trace on normalized induction of the corresponding Levi twist is
$\sum_p c_p u(\chi(p))$. Indeed, express the block shape by its subset of
simple roots. The image of any compact subgroup under the Levi projection
is compact, so the compact subgroup lemma in `CoverTwoBlockHermitian`
shows that $\chi$ is trivial there. The additional twisting scalar commutes
with the normalizing scalar. This identifies the inducing action with a
twist of the original inducing action. Admissibility of that action and
compactness of the flag quotient allow the use of
`Induction.exists_induced_distribution_twistCoefficients`.

`KPTemperedTraceVanishing.blockTwist` assumes temperedness of these
inductions for every $u$ with unitary values. The induced traces then vanish
for such $u$ by `KPTemperedTraceVanishing.tempered`. The finite sum formula
and `Induction.linearCombination_eq_zero_of_unitary` give vanishing for all
$u$, including the identity. This argument uses no finite length assumption.
