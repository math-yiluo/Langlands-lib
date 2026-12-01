# Exponents of nested constant terms

`Langlands.Global.nestedConstantTermExponent` proves
`Langlands.Global.NestedConstantTermExponentStatement`. For standard indices `R ≤ R' ≤ Q`,
write `φ_R = ∑_{κ ∈ s} c κ` and `φ_{R'} = ∑_{j : Fin k} f j` for the supplied polynomial-orbit
decompositions of the constant terms of an automorphic function `φ` on
`Q(F) U_Q(𝔸) \ G(𝔸)`. If `c κ ≠ 0` for `κ ∈ s`, then `fam.nestedExponentRestrict hRR' κ`
equals one of the parameters `ex j` of the second decomposition.
[Statement](AdelicNestedConstantTermExponentStatement.md)

## Proof

Write `A_J⁺` for `fam.positiveSplitComponent J` and `a^λ` for the unnormalized character value
`parameterPower F (fam.P J) λ a.val` at `a ∈ A_J⁺`.

1. Fix `κ ∈ s` with `c κ ≠ 0` and suppose its restriction `κ'` differs from every `ex j`.
   Apply `StandardParabolicFamily.exists_positiveSplitComponent_parameterPower_ne` from
   `AdelicWeakConstantTermComponentExtraction` to the finite image of `ex`. This gives one
   `a ∈ A_{R'}⁺` with `a^{ex j} ≠ a^{κ'}` for every `j`. Let `L` be the complex-linear left
   shift `adelicLeftShift` by the image of `a` in `G(𝔸)`. Put `z_j = a^{ex j}` and
   `p = ∏_j (X − z_j)^{n'+1}`.
2. For each `j`, `list_prod_exponentDifference_eq_zero_of_polynomialOrbit` applied to the list
   of `n' + 1` copies of `a` gives `(L − z_j)^{n'+1} f j = 0`, using
   `unnormalizedExponentDifference_eq_adelicLeftShift`. Then `aeval_prod_apply_sum_eq_zero`
   gives `p(L) φ_{R'} = 0`.
3. By `constantTerm_continuous_and_invariant`, the continuity and parabolic invariance of `φ`
   imply that `φ_{R'}` is continuous and invariant under `U_{R'}(𝔸) M_{R'}(F)`.
   `integrable_constantTermIntegrand_of_le` makes its constant term along `R` integrable at
   each point. In particular `φ_{R'}` lies in `radicalIntegrableSubmodule R R'`, the space of
   functions invariant under `U_{R'}(𝔸)` with integrable constant term along `R`.
4. Since `R ≤ Q`, the image of `R(F)` is contained in the parabolic quotient subgroup for `Q`
   by `rationalImage_le_parabolicQuotientSubgroup_of_le`. Thus `φ` is invariant under `R(F)`
   and `constantTerm_constantTerm_of_le_of_rationalParabolicInvariant` gives
   `(φ_{R'})_R = φ_R`. The commutation theorem `constantTerm_aeval_adelicLeftShift` on
   `radicalIntegrableSubmodule R R'` gives `p(L) φ_R = (p(L) φ_{R'})_R = 0`.
5. `exists_positiveSplitComponent_lift_with_values` gives `b ∈ A_R⁺` with the same image in
   `G(𝔸)` as `a`. Hence `L` is the action of `b` in `fam.splitComponentRepresentation R`.
   Each `c λ` for `λ ∈ s` belongs to the joint generalized eigenspace for the character
   `b ↦ b^λ` by `mem_jointGenEigenspace_of_hasUnnormalizedExponent`. Each such space is
   preserved by this action (`apply_mem_jointGenEigenspace`) and therefore by `p(L)`
   (`aeval_apply_mem_of_mapsTo`). The spaces are independent by
   `iSupIndep_unnormalizedCharacterEigenspace`. Since `∑_{λ ∈ s} p(L) (c λ) = p(L) φ_R = 0`,
   `iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero` gives `p(L) (c κ) = 0`.
6. `nestedPolynomialOrbitRestriction` gives `c κ` a polynomial orbit on `A_{R'}⁺` with
   parameter `κ'` and degree bound `n`. The joint generalized eigenspace condition at `a`
   makes `c κ` a generalized eigenvector of `L` for `e = a^{κ'}`. All the factors
   `e − z_j` are nonzero, so `p(e) ≠ 0`. The theorem
   `eq_zero_of_aeval_apply_eq_zero_of_mem_maxGenEigenspace` from `AdelicExponentLocalization`
   now gives `c κ = 0`, a contradiction. This theorem uses a Bézout identity for `p` and
   `(X − e)^m`, where `m` is a power for which `(L − e)^m` annihilates the vector.

The proof uses the continuity and parabolic invariance supplied by `IsAutomorphicOn` and the
pointwise polynomial-orbit identities of the summands. The finite image of `ex` is used to
choose `a`, and the product defining `p` ranges over all indices of the given decomposition.

## Sources

The comparison is derived from transitivity of constant terms and the independence of the
polynomial-exponential components along the split torus. C. Mœglin and J.-L. Waldspurger,
*Spectral Decomposition and Eisenstein Series* (1995), I.3.1–I.3.2, pp. 40–42, give the basis
of polynomial-exponential functions and the resulting uniqueness of the decomposition along
that torus. The Lean proof uses independence of joint generalized eigenspaces for the
corresponding uniqueness step. Source `moeglin-waldspurger-1995-cuspidal-components`,
SHA-256 `ce20e97e0e7b5008124763a26598dd024c66c926069ca07e92aa24afe91999f1`.

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*
(2011), §2, formula (1), p. 311, gives the exponent convention used in formula (11), p. 321,
for the truncated pairing. The restriction comparison is used to match exponents in such a
pairing. The Lean statement uses unnormalized left translation, so the scalar `a^λ` includes
the half-modulus factor when expressed in Lapid's normalized convention. Source
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`, volume PDF pp. 320 and 330,
SHA-256 `760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
