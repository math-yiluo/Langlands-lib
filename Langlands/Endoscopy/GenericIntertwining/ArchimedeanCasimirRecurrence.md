# Highest moments and the Casimir recurrence

Fix a Weyl lift $w$ between parabolic pairs $P,Q$, a unitary inducing
representation $\sigma$, and a measure satisfying `MeasureLaw` on the Borel
quotient. For a shift index $j$ write $\delta$ for the determinant shift
and $b_e$ for the integral moment with coefficient $e$. The input sections
have parameter $\nu+\delta$. Write $A$ for precomposition with `indCentral`
and $B$ for precomposition with `indLeviCasimir` for $Q$, both at this
input parameter.

`casimir_difference_mem` proves that for a highest moment of weight $c$,
$$
  A b_e-B b_e-
  \big(\chi_Q(w\nu-c)-\chi_P(\nu+\delta)\big)b_e
  \ \in\ \texttt{momentTarget},
$$
where $\chi$ denotes the split Casimir scalar. Membership means that an
entire scalar multiple with multiplier not identically zero has a regular
extension from the initial region to the shifted region.

Apply `indCasimir_decomposition` with respect to $Q$. Each positive
nilradical derivative gives a member of the target by `moment_nil_mod`.
Precomposition with the opposite derivative preserves membership. For the
split part write $\lambda_X=(w\nu)(X)+\rho_Q(X)-c(X)$ and $D_X$ for
precomposition with the split derivative. For a dual pair $X,Y$, the
remainder after subtracting the split scalar summand is
$$
 D_Y(D_X b_e-\lambda_X b_e)
 +(\lambda_X-2\rho_Q(X))(D_Y b_e-\lambda_Y b_e).
$$
Both terms belong to the target by `moment_split_mod` and stability under
derivatives and entire multipliers. This accounts for every summand.

`mem_meromorphicCoeffs_of_casimirs` assumes monic polynomials annihilating
$b_e$ under $A$ and $B$. The highest moment condition excludes the one
exceptional weight at the regular split element, so the scalar difference
is nonconstant. The operators commute, preserve extendible evaluations and
commute with scalar functions. `EntireStable.mem_saturation_of_difference`
therefore gives membership of $b_e$ itself.

`continuationOfCasimirAnnihilators` assumes in addition finiteness of the
measure on compact sets and `HasOppositeRepresentatives`. It constructs
`Continuation` given a fixed monic polynomial killing `indCentral` at all
parameters and, for each $j,e$, a monic polynomial in the Levi Casimir
whose image is killed by $b_e(\nu)$ for every $\nu$. The proof transfers
these relations via `aeval_familyPrecomp` and invokes
`continuationOfHighestMoments`. The two polynomial relations are hypotheses
of this construction.
