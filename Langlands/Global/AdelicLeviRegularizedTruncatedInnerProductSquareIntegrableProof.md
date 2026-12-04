# The regularized Levi integral of square-integrable inducing forms at zero

The theorem `leviRegularizedTruncatedInnerProductSquareIntegrable` proves
`LeviRegularizedTruncatedInnerProductSquareIntegrableStatement`. The statement gives a
threshold `c₀`, depending only on the fixed data of the group and the maximal compact subgroup
`K`. Let `Q` be a standard parabolic subgroup, `μ_M` any Haar measure on `M_Q(𝔸)`, `β` any
continuous compactly supported weight on the coordinates of `𝔞_Q`, with no normalization of
`∫ β`, `φ`, `ψ ∈ A^2_Q` square-integrable forms (`IsSquareIntegrableInducedForm`), `λ`, `λ'`
arbitrary complex parameters and `T` with `c₀ < α(T)` for every simple relative root `α`. Then
the weighted induced inner product `(φ, ψ)_Q` (`inducedInnerProduct`, with the same `μ_M` and
`β`) is a value at `ω = 0` of the meromorphic continuation of the weighted Levi integral
`∫_K I^{M_Q}(φ_λ(· k), ψ_{λ'}(· k), T, ω) dk` of the twisted forms `φ_λ`, `ψ_{λ'}`, with the
`A_Q`-central exponents `λ + ρ_Q`, `λ' + ρ_Q`. Both sides are linear in `β`.

The proof applies
`leviRegularizedTruncatedInnerProductSquareIntegrable_of_value` to three
theorems. The first is `regularizedTruncatedInnerProductPolyExp`, Lemma 5 (2).
The other two are analytic facts about the weighted Levi integral.
`ArthurTruncation.leviTwistedTruncatedInnerProductSquareIntegrableConvergence`
gives convergence of the square-integrable integral on a coordinate-open
neighbourhood of zero.
`ArthurTruncation.leviTwistedTruncatedInnerProductSquareIntegrableValue`
shows that its convergent value at zero equals the weighted induced inner
product.

The reduction first supplies the existence of a continuation value at a
generic parameter. It expands the constant terms into polynomial orbits,
uses Lemma 5 (2) for the ambient regularized integral, and divides by the
cone factor away from its singular hyperplanes. This converse factorization
needs a Haar measure compatible with the Iwasawa decomposition and a weight
of integral one; the Levi integral is linear in the measure and in the
weight, so an arbitrary Haar measure and weight reduce to that case. The open neighbourhood of
absolute convergence then gives the continuation value at zero. Twisting
the forms by the stated characters and shifting the central parameters
cancels pointwise in the weighted Levi integrand.

The sources are E. Lapid, *On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, 2011: the value formula in §5.2, printed p. 320,
and the continuation input in Lemma 5 (2), printed p. 321. The cone factor
comes from §7, printed p. 324, where Lapid evaluates the signed summands
`(−1)^{dim 𝔞_Q^G} I_Q` of `J_1(T, ω)` by the factor without the sign, for
`T ∈ 𝔞_0^G`. The signed factor for `I_Q` itself, with exponent
`ex_ω(T − T_G)` for arbitrary `T ∈ 𝔞_0`, is derived in the Library (module
`Langlands.Global.AdelicSplitComponentConeWeight`).
