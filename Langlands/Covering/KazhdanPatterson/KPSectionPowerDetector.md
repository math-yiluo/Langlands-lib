# Detecting rational powers by auxiliary determinants

Let $S$ be a finite set of finite places of a number field $K$. `IsKPSectionPowerDetector n S T` says that for a rational nonzero element with valuations divisible by $n$ outside $S$, being an $n$th power locally at all places in $T$ implies being an $n$th power in $K$.

## Choosing the places

Assume $n>0$ and $K$ contains a primitive $n$th root of unity. `exists_kpSectionPowerDetector` produces a finite detecting set inside any prescribed cofinite set of finite places.

The subgroup of elements satisfying the valuation condition is `powerSelmer K n S`. By `finite_map_powerSelmer` its image in $K^\times/K^{\times n}$ is finite. For each nonidentity class in that image, choose a place in the prescribed set where a representative fails to be a power. Such a place exists by `LocalGlobalUnitPowers.exists_pow_eq_of_eventually_pow`, using `finitePlaceCompletionRingEquiv` to compare the presentations of the local field. Any two representatives differ by a rational $n$th power, so the finite set of chosen places works for all representatives.

## Application to matrices

`IsKPSectionPowerDetector.determinant_pow` applies the criterion to a rational invertible matrix conjugate into the integral general linear group at every finite place outside $S$. Conjugation preserves the determinant. Both the integral determinant and its inverse belong to the local integer ring, so `exists_pow_eq_unitExponent_of_local` gives the valuation condition with local power factor one.

Finally `kpSection_power_of_normalize` applies over an arbitrary field. If $\det x=y^n$ and $g^n=(\det x)^{-(2c+1)}x$ in the scalar matrix notation of `kpTraceRationalNormalize`, then $(y^{2c+1}g)^n=x$ because the scalar matrix commutes with $g$.
