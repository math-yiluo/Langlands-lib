# Classes of adic étale cohomology vanishing at a torsion stage

This module proves one lemma about the `ℓ`-adic étale cohomology
`H^q = lim_m H^q(X, T_m)` of an `ℓ`-divisible system `T` of étale sheaves of
`R`-modules on a scheme `X`, the object
`EtaleAdicCohomology.adicCohomology X R q` applied to `T.tower`.

## Result

`Langlands.Cohomology.DivisibleSystem.exists_eq_pow_smul_of_adicCohomologyπ_eq_zero`:
let `r` and `q` be natural numbers and assume the étale reduction sequence
`etaleReductionSequence X R T r q` (module
[DerivedReductionSequence](DerivedReductionSequence.md))

`H^q / ℓ^r H^q ⟶ H^q(X, T_r) ⟶ H^{q+1}[ℓ^r]`

is short exact. If the projection
`EtaleAdicCohomology.adicCohomologyπ q T.tower r` of a class `x ∈ H^q` to
`H^q(X, T_r)` is zero, then `x = ℓ^r • y` for some `y ∈ H^q`.

The hypothesis is the second half of the conclusion of
`EtaleAdicFiniteGenerationStatement` (module
[EtaleAdicFiniteGenerationStatement](EtaleAdicFiniteGenerationStatement.md)),
which asserts short exactness for every `r` and `q` when the torsion-stage
cohomology is finite.

## Proof

Short exactness makes the first map `f` of the sequence injective
(`ShortComplex.ShortExact.moduleCat_injective_f`). By
`DivisibleSystem.reductionπ_derivedAdicReductionSequence_f`, the composite of
the reduction `reductionπ ℓ H^q r : H^q ⟶ H^q / ℓ^r H^q` with `f` is the
limit projection to `H^q(X, T_r)`. So the reduction of `x` is sent by `f` to
zero, and it is zero by injectivity. The short complex
`H^q --ℓ^r--> H^q --reductionπ--> H^q / ℓ^r H^q` is exact because
`reductionπ` is a cokernel of `powSMul ℓ r` (`reductionπIsCokernel`, module
[Reduction](Reduction.md)). Hence `x` lies in the image of multiplication
by `ℓ^r`. The last step rewrites `powSMul ℓ r`, which is the natural-number
multiple `ℓ^r • 𝟙`, as scalar multiplication by `(ℓ : R)^r`.

## Mathematical origin

This is the elementary consequence of the exact sequence
`0 → H^q / ℓ^r H^q → H^q(X, T_r) → H^{q+1}[ℓ^r] → 0` used in J. S. Milne,
*Étale Cohomology* (1980), Chapter V, §1, Lemma 1.11 and its proof
(pp. 165–166): the kernel of the projection `H^q → H^q(X, T_r)` is
`ℓ^r H^q`.
