# Which ordinary representations can the first auxiliary test detect?

`HasKPFirstTraceRow μ ρ ha t` asks for a single Schwartz–Bruhat function that satisfies the ordinary first-place conditions in `RealizesKPTraceRow` and whose trace on every member of the family is the indicator of equivalence to `ρ t`. For irreducible admissible representations of positive-rank general linear groups over a characteristic-zero nonarchimedean local field, all with the same central character, `hasKPFirstTraceRow_iff` proves that this is equivalent to supercuspidality of `ρ t`.

## Proof

The new direction uses only the supercusp condition of `KPTraceComparisonStatement`. For any proper standard parabolic, let $q$ denote the Jacquet quotient by its unipotent radical $U$. Pair $q(\pi(f)v)$ with an arbitrary algebraic linear functional $L$. The integrated action gives the integral of $f(x)L(q(\pi(x)v))$. Scale Haar measure to give the standard compact subgroup mass one and use the Iwasawa decomposition $x=muk$ from `TwistedVanDijk.iwasawa_measure_eq`. The coefficient is independent of $u$ since $mum^{-1}$ lies in $U$. For each $m,k$ the integral of $f(muk)$ over $U$ is zero. Fubini gives zero for every pairing, proving `IsGLSupercuspForm.jacquet_zero`. The integral lemma also handles Lean's convention that a nonintegrable function has integral zero.

Each left translate of $f$ is again a supercusp form. Hence the entire orbit of any vector in the image of $\pi(f)$ maps to zero under $q$. If this operator is nonzero and the representation irreducible, one such orbit spans. Surjectivity of $q$ gives the vanishing of the Jacquet quotient. The standard-parabolic criterion gives supercuspidality, proving `supercuspidal_of_action`. Nonzero character trace implies nonzero action by the finite-rank trace definition. Apply `supercuspidal_of_trace` to the diagonal entry of the row, which is one. Conversely, `exists_kpSupercuspTraceRow` supplies the required test for a supercuspidal member.

## Scope

This is a deduction from the local test restriction used in the comparison of Flicker–Kazhdan, *Metaplectic correspondence* (1986), §§18 and 20, as applied in §28. The criterion describes the ordinary test functions available for isolating a representation. Essential square integrability alone does not furnish the required supercuspidality argument. The criterion makes no assertion about whether a particular global competitor with a nonsupercuspidal ordinary witness exists.
