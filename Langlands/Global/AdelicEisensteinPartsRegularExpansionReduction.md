# Regular expansions of the main part and the remainder from the fibre formula

Module `Langlands.Global.AdelicEisensteinPartsRegularExpansionReduction`.

## Statement

`EisensteinPartsRegularExpansionReductionStatement` is the implication

`BruhatSummandConstantTermFibreStatement.{0} → EisensteinPartsBruhatIdentificationStatement →
EisensteinPartsRegularExpansionStatement`,

and `eisensteinPartsRegularExpansionReduction` proves it. It uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

- `EisensteinPartsRegularExpansionStatement` (module
  `Langlands.Global.AdelicEisensteinConstantTermPartsPremises`): at regular parameters the
  constant terms along `R ⊆ Q` of the main part `M_Q` and of the remainder `ℰ_Q` of the constant
  term of an Eisenstein family are sums of polynomial orbits with the Bruhat labels
  `[s(μ + λ)]_R + ρ_R` of Lapid's (13). The cells of the main part satisfy
  `s M_P s⁻¹ ⊆ M_Q`. The cells of the remainder satisfy `s M_P s⁻¹ ⊈ M_Q`.
- `BruhatSummandConstantTermFibreStatement` (module
  `Langlands.Global.AdelicBruhatSummandConstantTermFibreStatement`): the constant term along `R` of
  the Bruhat summand of a cell `x` along `Q` is integrable and is the sum of the Bruhat summands
  along `R` of the cells in `W_Q x W_P` (Lapid 2011, p.322).
- `EisensteinPartsBruhatIdentificationStatement` (module
  `Langlands.Global.AdelicEisensteinPartsBruhatIdentificationStatement`): at regular parameters
  `M_Q(λ) = ∑_{x full source} ∑_l b_l(λ) · bQ.summand x (v l) λ` and
  `ℰ_Q(λ) = ∑_{x not full source} ∑_l b_l(λ) · bQ.summand x (v l) λ` (Lapid 2011, Proposition 4
  and (12)).

## Proof

Fix the data of `EisensteinPartsRegularExpansionStatement`, `SQ ⊆ Δ_0` with `Q = P_SQ`, a
standard `R ≤ Q` and the given Bruhat data `bR = bruhat R` for `(P, R)`. Choose standard Bruhat
data `bQ` for `(P, Q)` (`nonempty_standardBruhatConstantTermData`), the finiteness of the relative
Weyl group (`IsConnectedReductive.finite_relativeWeylGroup`), and the Iwasawa property of `K` for
the minimal standard parabolic (the hypothesis `hK` for the empty set of simple roots).

1. **Regularity.** `exists_isRegularParameter_of_coroot_lt` turns each regularity threshold of the
   standard root presentation of `P` into a threshold for `IsStandardRegularParameter` (the
   restriction to the torus `restrictToTorus` is the family's `torusRestrictReal`). For each
   `v_l`, convert the thresholds of the fibre formula and the Bruhat constant-term formula
   along `R` (`standardBruhatConstantTerm`). The common threshold `R₀` is the larger of the
   threshold for the identification and the sum of the nonnegative parts of all the converted
   thresholds.
2. **The two parts as Bruhat sums along `Q`.** `EisensteinPartsBruhatIdentificationStatement`,
   applied with the regular-region clause of the hypothesis on `Erel`, writes `φM SQ λ` and
   `φE SQ λ` as `∑_{x : p x} ∑_l b_l(λ) · bQ.summand x (v l) λ` with `p x` the full-source
   condition `bQ.sourceIndex x = idx J` or its negation.
3. **Constant terms along `R`.** `constantTerm_sum_fibres` (module
   `Langlands.Global.AdelicBruhatSummandExponentExpansion`), with the integrability and the fibre
   formula of `BruhatSummandConstantTermFibreStatement` for each `v_l`, gives
   `C_R(∑_{x : p x} ∑_l b_l(λ) · bQ.summand x (v l) λ) = ∑_l b_l(λ) ∑_{s : p(ι_{Q,R} s)} bR.summand s (v l) λ`.
   By `sourceIndex_fibreIndex_eq_iff` (module `Langlands.Global.AdelicBruhatFibreCombinatorics`)
   and `(finsetIndex SQ).val = SQ` (as `SQ ⊆ Δ_0`), `ι_{Q,R}(s)` has full source exactly when
   `s β ∈ ℤ⟨SQ⟩` for all `β ∈ Δ_0^P`; so the main part gives the cells with this property and
   the remainder the others.
4. **Exponent expansions of the cells.** For each cell `s` of `bR` and each `l`,
   `exists_nonzero_isAutomorphicExponentDecomposition` gives an automorphic exponent
   decomposition `(es s l, ec s l)` of the constant term of `v_l` along the source `P_s` of the
   cell with nonzero components and a degree `nd s l`; the constant term is automorphic by
   `constantTermAutomorphy`. Let `n` be the maximum of the `nd s l`.
   `StandardBruhatConstantTermData.summand_exponentExpansion`, with the integrability and
   summability of the Bruhat constant-term formula along `R`, writes
   `bR.summand s (v l) λ = ∑_{μ ∈ es s l} t_{s,l,μ}(λ)` with `t_{s,l,μ}(λ)` of polynomial orbit of
   degree at most `n` along `R` and exponent `exponentSlope λ + exponentOffset (μ + ρ_{P_s})`.
5. **The labelled lists.** For the main part (resp. the remainder) the labels are indexed by the
   triples `(s, l, μ)` with `s` a cell with (resp. without) `s M_P s⁻¹ ⊆ M_Q`, `l` an index and
   `μ ∈ es s l`, enumerated by `Fintype.equivFin`. The label of `(s, l, μ)` is the slope
   `exponentSlope` of the cell and its offset `exponentOffset` at `μ + ρ_{P_s}`, which is an
   `IsLabel` with the cell `s`, the index `l`, the decomposition `(es s l, ec s l)` and the nonzero
   component `ec s l μ`. These lists do not depend on `λ`. At an `R₀`-regular `λ` the function of
   `(s, l, μ)` is `b_l(λ) · t_{s,l,μ}(λ)`, of polynomial orbit of degree at most `n` with the same
   exponent (`hasPolynomialOrbit_const_mul`), and the constant term along `R` of the part is the
   sum of these functions (regrouping of the finite sums).

## Relation to the source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), §6: Proposition 4 (p.321), the constant term along `R ⊆ Q` of the
summands, the map `ι_{Q,R}`, (12) and (13) (p.322). The proof follows Lapid's argument at
regular parameters: the constant term along `R` of the main part is the sum of the summands of
the cells `s` with `ι_{Q,R}(s) ∈ Ω(P; Q)`, and that of the remainder is the sum over the other
cells. For a cell `s` and an inducing form `φ`, the normalized labels in its expansion belong
to `[s(E_{P_s}(φ) + λ)]_R`. The polynomial-orbit labels add `ρ_R` to these normalized labels,
and individual terms in the expansion may be zero.
