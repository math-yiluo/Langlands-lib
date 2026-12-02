# Exponent expansions of the Bruhat summands with normalized source exponents

Module `Langlands.Global.AdelicBruhatSummandExponentExpansion`, namespace
`Langlands.Global.StandardParabolicFamily`.

## Exponent decompositions

`exists_nonzero_isAutomorphicExponentDecomposition`: let `K` be a maximal compact subgroup with the
Iwasawa property for the minimal standard parabolic and maximal compact Levi pullbacks, and `ψ`
automorphic on `U_Q(𝔸) M_Q(F) \ G(𝔸)`. Then `ψ` has an automorphic exponent decomposition
(`IsAutomorphicExponentDecomposition`: `ψ = ∑_{μ ∈ es} ec μ`, each `ec μ` automorphic with
normalized exponent `μ`) whose components are all nonzero, and there is one `n` such that every
`ec μ` has polynomial orbits of degree at most `n` with the unnormalized exponent `μ + ρ_Q`
(`HasPolynomialOrbit`). Proof: the Library's `automorphicExponentDecomposition` gives a
decomposition with unnormalized exponents (`HasUnnormalizedExponent`); remove the zero
components (`Finset.sum_filter_ne_zero`), shift the exponents by `ρ_Q` (`hasExponent_iff`), and
take the maximum of the degrees.

## Constant terms along `R` of combinations of summands along `Q`

`constantTerm_sum_fibres`: let `bQ`, `bR` be standard Bruhat data for `(P, Q)` and `(P, R)`, and
let `Φ x l` (indexed by the cells `x` of `bQ`) and `Ψ s l` (indexed by the cells `s` of `bR`) be
functions such that `Φ x l` has an integrable constant-term integrand along `R` and its constant
term along `R` is `∑_{s ∈ W_Q x W_P} Ψ s l`. Then for scalars `β_l` and a predicate `p` on the
cells of `bQ`,
`C_R(∑_{x : p x} ∑_l β_l Φ x l) = ∑_l β_l ∑_{s : p(fibreIndex bQ bR s)} Ψ s l`.
The integrability of the inner sums follows from integrability under scalar multiplication and
finite sums. The proof applies `constantTerm_finset_sum` with coefficients equal to one for the
outer sum and with coefficients `β_l` for the inner sums. It then applies `sum_fibres` to
regroup by the fibres of `fibreIndex bQ bR`, which gives `ι_{Q,R}` when `R ⊆ Q`.
[Linearity](AdelicEisensteinFamilyLinearity.md) · [Bruhat fibres](AdelicBruhatFibreCombinatorics.md)

## Exponent expansion of one summand

`StandardBruhatConstantTermData.summand_exponentExpansion`: let `b` be standard Bruhat data for
`(P, J)`, `φ` automorphic on `U_P(𝔸) M_P(F) \ G(𝔸)`, `w` a cell, and `(es, ec)` an automorphic
exponent decomposition of the constant term `φ_{P_w}` of `φ` along the source `P_w` of the cell
whose components have polynomial orbits of degree at most `n` with the exponents `μ + ρ_{P_w}`.
At a parameter `λ` at which the intertwining integrands of the cell are integrable and the sums
over the cosets `Q_w(F) \ P_J(F)` are summable, the summand `b.summand w φ λ` is `∑_{μ ∈ es} t_μ`,
where `t_μ` has polynomial orbits along `P_J` of degree at most `n` with the exponent

`exponentSlope λ + exponentOffset (μ + ρ_{P_w})`,

the affine label `[w(μ + λ)]_J + ρ_J` of E. Lapid, *On Arthur's asymptotic inner product formula
of truncated Eisenstein series*, Clay Math. Proc. 13 (2011), §6, p.322 (13). Proof: the
summand is the coset series of the Bruhat piece of the cell; apply the Library's
`StandardBruhatPiece.pieceSeries_exponentExpansion` to the decomposition with unnormalized
exponents `μ + ρ_{P_w}` (the image of `es` under the shift, which is injective), using the
continuity and invariance of the constant term (`constantTermAutomorphy`) and of the
components.
