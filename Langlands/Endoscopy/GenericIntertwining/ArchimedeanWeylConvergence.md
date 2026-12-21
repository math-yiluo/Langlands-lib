# Absolute convergence of the smooth Weyl integral

`WeylLift.exists_realizes_in_chamber` gives a real $c$ such that for every $\nu\in P.\mathrm{positiveConeTranslate}(c)$ and every unitary Hilbert realization of the inducing representation there is a unique continuous intertwiner realizing the quotient integral. The translate requires $\operatorname{Re}\nu(H_\alpha)>c$ for all positive restricted roots, using the trace dual $H_\alpha$. This gives the initial convergence part of the unnormalized integral in AGIKMS, arXiv:2410.13504v3, §1.7, pp. 24–25. It applies also to the identity representative for a change between parabolics with a common Levi.

The Borel measure on the quotient must be finite on compact sets and satisfy `MeasureLaw` of `ArchimedeanIntegral`. `HasOppositeRepresentatives` asks that each coset have a representative $u\in N_Q$ with $n=w^{-1}u^{-1}w\in\bar N_P$. No uniqueness or measurable selection of these representatives is required. The result uses no inner-type, connectedness, irreducibility, temperedness or continuation assumption. Establishing the geometric hypotheses for particular parabolics and measures is separate from the estimate.

## Height of a contracted element

`nonneg_height_of_contracted` derives a sign estimate from `IwasawaHeightFlow`. Suppose $D$ is trace dual to $\eta$ and $\exp(tD)g\exp(-tD)\to 1$ as $t\to+\infty$. Pass to a minimal refinement $S$ of $P$. By `traceForm_refinement_projection` the same vector $D$ in the larger split space is dual to the pullback of $\eta$ by the split projection. Along this flow `antitone_iwasawaHeight_splitFlow` makes that functional of the $S$-height decreasing in the weak sense. Its limit is zero by continuity. The projection formula `splitProjection_inductionSplitCoord_refinement` with compact element $1$ identifies its initial value with $\eta(H_P(g))$, proving nonnegativity. `inductionSplitCoord` and `iwasawaHeight` both compute the split coordinate of the inducing component.

For a real $A$, `shiftedExponent` is $\eta=\operatorname{Re}\nu-(A-1)\rho_P$. By finiteness of the positive roots, taking the chamber threshold to bound all $\alpha(D_0)$ for $D_0$ dual to $(A-1)\rho_P$ makes the dual of $\eta$ strictly positive on all positive roots. This contracts the whole opposite radical by `tendsto_oppositeSplitConj`. The more general `ContractsOpposite` requires contraction only for the $n$ above. For either condition the sign estimate gives

$$
(\operatorname{Re}\nu+\rho_P)(H_P(n))\ge A\rho_P(H_P(n)).
$$

`exists_bound_inductionSplitCoord_left` controls the change in the functional under left multiplication by $w$. Since $u^{-1}w=wn$, this bounds the scalar weight of the integral by $\exp(C-A\rho_P(H_P(n)))$, with $C$ allowed to depend on $\nu$.

## Measuring the regions of decay

Write $H$ for `P.regularElement` and $D_t$ for conjugation by $\exp(tH)$ on $\bar N_P$. The compact log ball $L$ and the shell estimate come from `OppositeXiIntegrability`. Each $n$ first enters $L$ at some nonnegative integer time. If the first entry is $t=j+1$, `exists_splitCoord_lower_on_oppositeShell` gives $\rho_P(H_P(n))\ge\delta t/2-B$ with $\delta>0$ and $B$ independent of $j,n$.

`exists_compact_core` maps the elements $w n^{-1}w^{-1}$ with $n\in L$ lying in the closed subgroup $N_Q$ to a compact set $K$ on the quotient. This quotient is Hausdorff because the intersecting subgroup is closed. For $X=w.\mathrm{split}^{-1}(tH)$ the conjugation map $\phi_t$ of `MeasureLaw` carries $[u]$ to a class represented by the element corresponding to $D_t n$. Its pushforward scales the measure by $\exp(ta)$, where $a=\rho_P(H)-\rho_Q(w.\mathrm{split}^{-1}H)$.

Choose $A>0$ so that $b=A\delta/2>a$. The quotient is covered by $K$ and the measurable sets

$$
\phi_{j+1}^{-1}(K)\cap\{z\mid W_\nu(z)\le \exp(C+AB-(j+1)b)\},\qquad j\ge 0.
$$

Each set has mass at most $\exp((j+1)a)\mu(K)$. The resulting geometric series converges. `integrable_of_exp_cover` formalizes this argument with `integrableOn_iUnion_of_summable_integral_norm`, without requiring disjointness. `exists_integrable_weight_of_contracted` gives the criterion for a contracting shifted exponent, and `exists_integrable_weight` gives the translated chamber. Finally `integralOperator`, `continuous_of_realizes` and `unique_realizes` give the full assertion for smooth sections.
