# Polynomial exponential dependence of the linear truncated Levi pairing

`Langlands.Global.RelativeTruncatedLinearPairingPolyExpStatement` states that the pairing
of a relatively truncated automorphic form with an untruncated one on a standard Levi
quotient is integrable and polynomial exponential in the truncation parameter on a
translated positive chamber. Its sole import supplies `relativeTruncatedInnerProductExponent`
and the common setting for the two pairings. [Double-truncation statement](AdelicRelativeTruncatedInnerProductPolyExpStatement.md)

## Provenance

This is a derived form of Lapid's formula (11), which pairs two truncated automorphic forms.
Lapid uses the projection property of `Λ^t` in the proof of Lemma 5(1) and cites Lapid–Rogawski,
Proposition 8.4.1, for (11) in the proof of Lemma 5(2). Applied on the Levi `M_Q`, the
projection identity yields `(Λφ, Λψ) = (Λφ, ψ)` for forms on the translated slice
`m ↦ m g`. Here `Λ = Λ^{t,Q}` acts on `G(𝔸)` and the pairings use `M_Q(F) \ M_Q(𝔸)¹`.
The identity, including integrability of both products, is the subject of
`RelativeTruncationProjectionPairingStatement`. Taking the larger of its regularity
threshold and the one here gives `RelativeTruncatedInnerProductPolyExpStatement` with
the same witness `P` and exponent set. Arthur's idempotence and self-adjoint pairing
formulas are the source of the projection argument. [Projection pairing statement](AdelicRelativeTruncationProjectionPairingStatement.md)

## Hypotheses and conclusion

Fix a number field `F`, an affine connected reductive `G` locally of finite type, a
maximal split torus `i` with domain `T`, and a generic cocharacter `ν`. The standard
parabolic family is `𝓕 = StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`.
Fix the relative-root reflection data `D`, the bijectivity `hρ` of real character
restriction from the minimal standard parabolic to `T`, the smoothness datum
`hsmooth : SmoothOfRelativeDimension d G.X.hom`, and the closed matrix representation
`rho`. The subgroup `K` is maximal compact, is Iwasawa for the minimal standard parabolic
(`hK₀`) and for every standard parabolic, and is compatible with the positive torus in
every algebraic Siegel setup. Its archimedean subgroup `K_∞` is the comap of `K` along
`ofInfinite F G`.

There is a real threshold `c₀` such that for every `b, n : ℕ` there is a budget `l : ℕ`.
These choices apply to each `SQ ⊆ simpleFinset ν hG hi` with `Q = 𝓕.finsetIndex SQ`,
each Haar measure `μM` on `M_Q(𝔸)¹` with `M_Q = 𝓕.M Q`, and each pair of forms `φ`, `ψ`
satisfying `𝓕.IsAutomorphicOn hsmooth K_∞ rho Q`. The measure `μMQ` on
`M_Q(F) \ M_Q(𝔸)¹` is the `LeftCosetSpace.discreteQuotientMeasure` induced by `μM`.

The given families `k` and `k'` have `k S, k' S ≤ b` for every standard index `S`.
For each `S ≤ Q` the constant terms `𝓕.constantTerm S φ` and `𝓕.constantTerm S ψ` are
sums of `f S j` and `f' S j'` over `j : Fin (k S)` and `j' : Fin (k' S)`, respectively.
Each summand satisfies `𝓕.HasPolynomialOrbit S (lam S j) n (f S j)` or the corresponding
condition with `lam'` and `f'`. The labels are complex character parameters of `P_S = 𝓕.P S`.
The orbit condition bounds the degree after dividing by the unnormalized character of
the positive split component. The decompositions allow repeated labels, zero summands,
and cancellation.

The allowed set `A` consists of `relativeTruncatedInnerProductExponent F i ν hG hi hν D SQ S
(lam S j) (lam' S j')` for every `S ≤ Q` and every such pair of summands. In character-space
notation the form is `t ↦ ⟨λ + λ̄' − 2ρ_S, (t^Q)_S⟩`, with `t^Q = t − t_Q` and
`t_Q = ArthurRelative.levelProjection hG hi ν D SQ t`. The subscript `S` is `toCharacterDual`
at `S`. The unnormalized labels `λ` and `λ'` yield Lapid's normalized labels `λ − ρ_S`
and `λ' − ρ_S`, and the second label enters conjugated. On `𝔞_S^Q` the half-modulus agrees
with that of `P_S ∩ M_Q` in `M_Q` because the modulus contribution from `U_Q` is a character
of `Q` whose logarithmic parameter vanishes on those directions.

For each `g ∈ G(𝔸)` there exists `P : V T → ℂ` with `IsPolyExpWithin A l P`. This means
that `P` is a sum of polynomial multiples of exponentials from `A`, with the sum of
degree bounds plus one per summand at most `l`. Write `x(q)` for the image of the
representative `q.out` of a quotient point under `AdelicGroupPoints.map` along
`𝓕.l Q ≫ 𝓕.p Q`, multiplied on the right by `g`. For every `t ∈ V T` such that
`α(t) > c₀` for all simple relative roots `α` of `G`, the function
`q ↦ Λ^{t,Q} φ(x(q)) · conj(ψ(x(q)))` is `μMQ`-integrable and its integral equals `P t`.
Here `Λ^{t,Q} = relativeTruncation hG hi D hK₀ hρ SQ t`. The threshold precedes the input
bounds, the budget depends on `b` and `n` once the ambient data are fixed, and `P` is
chosen before `t`.

## Mathematical argument

1. Fix a sufficiently regular base parameter `t₁` and write `t = t₁ + X`. Arthur's
   inversion formula expands `Λ^{t₁+X,Q} φ(x)` as the sum over `R ⊆ Q` and
   `δ ∈ R(F) \ Q(F)` of `Λ^{t₁,R} φ(δx) Γ'^Q_R(H₀(δx) − t₁, X)`. The inversion gives
   this sign convention with the factor `(−1)^{dim 𝔞_{Q'}^Q}` on the `Q'`-summand
   of `Λ^{t,Q}`. This is Arthur's relative sign on p. 73 and the sign in Lean.
   Lapid's printed relative formula on p. 312 uses `(−1)^{dim 𝔞_{Q'}^G}`.
2. The rational cosets identify with `(R ∩ M_Q)(F) \ M_Q(F)` since `U_Q ⊆ R`.
   Unfolding the `R`-term gives an integral over `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`.
   The truncated factor and the kernel are invariant under `(U_R ∩ M_Q)(𝔸)`.
   Averaging the second factor over this unipotent quotient replaces it by `ψ_R`,
   using `U_R = (U_R ∩ M_Q) U_Q` and the left `U_Q(𝔸)`-invariance of `ψ`.
3. Use Iwasawa coordinates for `R ∩ M_Q` with an Iwasawa compact subgroup of
   `M_Q(𝔸)`, for instance the image of `Q(𝔸) ∩ K` under `Q → M_Q`. Iwasawa
   coverage follows by factoring a point of `M_Q(𝔸)` with the ambient `R(𝔸) K`
   and projecting both factors from `Q(𝔸)`. These coordinates give the density
   `e^{−2ρ_R(H)}` in the split variable `H ∈ 𝔞_R^Q`. The kernel sees `H` up to a
   bounded shift for fixed `g`, coming from the compact coordinate and `t₁`.
   Lemma 2.1 confines this variable to a compact set for fixed `X`. The rapid
   decrease of `Λ^{t₁,R} φ` in the remaining Levi variable and the moderate growth
   of `ψ` give absolute convergence for unfolding.
4. The truncation `Λ^{t₁,R}` uses `φ_R` and commutes with the split-component
   translations of `R`. Each pair of labels gives a polynomial of degree at
   most `2n` times `e^{⟨ξ,H⟩}`, with `ξ = λ + λ̄' − 2ρ_R`. Arthur's
   Lemma 2.2 evaluates the kernel transform for generic `ξ`, with exponents
   `X ↦ ⟨ξ, (X^Q)_{R'}⟩` for `R ⊆ R' ⊆ Q`. Differentiation in `ξ` treats the
   polynomial factor. Compact support gives pointwise convergence under
   perturbation of `ξ`, and the limit argument of Lapid's Lemma 1 handles the
   degenerate parameters with the limiting projected exponents and a bounded
   multiplicity budget. These exponents and degree bounds give a fixed
   finite-dimensional space for the dependence on `X`. The coefficients can be
   recovered from finitely many evaluations in `X`, so absolute convergence
   at those parameters allows integration of the coefficients.
5. Group the constant-term summands by label and use the groups with nonzero
   sum. The identity `φ_R = (φ_{R'})_R` and commutation of that averaging with
   split-center translations of `R'` put each surviving restricted label among
   those supplied at `R'`. The same applies to `ψ`. The half-modulus restricts
   from `ρ_R` to `ρ_{R'}` since the roots from `U_R ∩ M_{R'}` vanish on
   `𝔞_{R'}`. The projected forms from the kernel transform therefore lie in
   `A`. Replacing `X` by `t − t₁` preserves the exponents and degrees. The finite
   parabolic family and the bounds `b`, `n` bound the resulting budget.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), pp. 309–331. See §2, printed pp. 311–312, for the exponent
  normalization and relative truncation, §4, printed pp. 315–316, for `PE^V(A)`,
  `PE^V_{≤ l}(A)` and Lemma 1, and printed p. 321 for formula (11) and the projection
  remark in the proof of Lemma 5. Source `lapid-2011-asymptotic-inner-product-truncated-eisenstein`,
  SHA-256 `760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
  [Clay Mathematics Proceedings](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=330)
- J. Arthur, *The trace formula in invariant form*, Ann. of Math. 114 (1981), pp. 1–74.
  See §2, printed pp. 13–17, for `Γ'`, the inversion formula, support and Fourier
  transform (Lemmas 2.1 and 2.2), and their use in computing `J^T` on pp. 16–17.
  Source `arthur-1981-trace-formula-invariant-form`,
  SHA-256 `6bdf32990eb33b6d02a7bd858ace66fc85cebe2e97dca1a4be082afd958d3a43`.
  [Collected works](https://www.claymath.org/library/cw/arthur/pdf/10.pdf#page=13)
- J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005).
  See §13, Proposition 13.1 on printed p. 68 and the orthogonal projection remark
  on p. 69, Proposition 13.2(a) on p. 71 for rapid decrease, and p. 73 for the
  sign of partial truncation. Source `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`,
  SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
- J. Arthur, *A trace formula for reductive groups II*, Compos. Math. 40 (1980),
  pp. 87–121. See Lemma 1.3, printed pp. 91–92, for the self-adjoint pairing of
  a slowly increasing function and a rapidly decreasing function.
  Source `arthur-1980-trace-formula-reductive-groups-II`,
  SHA-256 `12f250ae40730909b8cc1e9c0d679840fd0e57676f2772800f8688c125b6440f`.
  [Numdam](https://www.numdam.org/item/CM_1980__40_1_87_0/)
