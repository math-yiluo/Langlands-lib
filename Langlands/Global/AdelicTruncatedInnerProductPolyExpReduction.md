# Formula (11) on `G` from formula (11) on the Levi subgroups

Module `Langlands.Global.AdelicTruncatedInnerProductPolyExpReduction`, namespace
`Langlands.Global`. It proves the implication

- `truncatedInnerProductPolyExp_of_relative :
  RelativeTruncatedInnerProductPolyExpStatement → TruncatedInnerProductPolyExpStatement`,

together with one lemma used in its proof:

- `StandardParabolicFamily.isIso_leviEmbedding_of_eq_top`: for a standard parabolic family
  `fam` and the full standard index `J = fam.top`, the Levi embedding
  `fam.l J ≫ fam.p J : M_G → G` is an isomorphism of group schemes.

The proof also uses that the relative truncation for the full parabolic is Arthur's truncation:
for a left `G(F)`-invariant `φ`,
`relativeTruncation … (simpleFinset ν hG hi) T φ = truncation … T φ`, that is,
`Λ^{T,G} φ = Λ^T φ` (`ArthurTruncation.relativeTruncation_simpleFinset`, module
`Langlands.Global.ArthurRelativeTruncationFull`).

The proposition `TruncatedInnerProductPolyExpStatement` (module
`Langlands.Global.AdelicTruncatedInnerProductPolyExpStatement`) states Lapid's formula (11) on
`G(F) \ G(𝔸)¹`: the truncated inner product `∫ Λ^t φ · conj(Λ^t ψ)` is a polynomial
exponential in `t` with exponents in a prescribed finite set and degree budget, uniformly for
`t` sufficiently regular. The proposition `RelativeTruncatedInnerProductPolyExpStatement`
(module `Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpStatement`) states the same
formula for the relative truncation `Λ^{t,Q}` on the Levi quotient `M_Q(F) \ M_Q(𝔸)¹` of every
standard parabolic `Q`, at every point `g ∈ G(𝔸)`, for every Haar measure on `M_Q(𝔸)¹`, with one
threshold `c₀` and one budget `l` for all `Q`. This module derives the first proposition from the
second at `Q = G` and `g = 1`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`, formula (11), printed p. 321
(PDF p. 330). Lapid states (11) for `G`; its Levi version is the same formula applied to the
reductive group `M_Q`. The relative truncation is defined in J. Arthur, *An introduction to the
trace formula* (2005), in the volume registered as
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, §13, printed p. 73: for `P_1 = G` the
operator `Λ^{T,P_1}` is Arthur's truncation `Λ^T` of (13.1), p. 68. The reduction itself is
internal to the Library: it only transports the relative statement at `Q = G` along the Levi
isomorphism `M_G ≅ G`.

## Proof

**The Levi embedding at the full index.** `isIso_leviEmbedding_of_eq_top` substitutes
`J = fam.top`. The parabolic `P_G` has full range in `G`
(`standardParabolicEndpoints`, through the compatibility `fam.isCompatible fam.top`), so the
embedding `fam.p fam.top`, a monomorphism, is an isomorphism (`isIso_of_full_range`). A Levi subgroup of a
parabolic that is an isomorphism is itself an isomorphism (`isIso_of_isIso_parabolic`, using that
`G` is connected reductive), and the composite of two isomorphisms is one.

**The reduction.** Fix the data of `TruncatedInnerProductPolyExpStatement` and take the
threshold `c₀` and, for given `b` and `n`, the budget `l` that the relative statement provides
for the same data. Let `SQ = simpleFinset ν hG hi`, so that `Q = 𝓕.finsetIndex SQ` is the top
index `𝓕.top`.

1. The automorphy hypotheses on `φ` and `ψ` are those at `𝓕.top`; they give the left
   `G(F)`-invariance of `φ` and `ψ` (`StandardParabolicFamily.isAutomorphicOn_top_iff`).
2. Let `j₀ : M_Q ≅ G` be the Levi isomorphism and `e : M_Q(𝔸)¹ ≃ G(𝔸)¹` the induced
   isomorphism of topological groups (`normOnePointsIso`). The measure `μM`, the image of `μ₁`
   under `e⁻¹`, is a Haar measure on `M_Q(𝔸)¹`, and `e` carries `μM` to `μ₁`
   (`Measure.map_map`).
3. The relative statement at `SQ`, with the Haar measure `μM`, the same forms, expansions and
   labels, and `g = 1`, gives a polynomial exponential `P` in `IsPolyExpWithin A_Q l`. Its
   exponent set `A_Q` is built from `relativeTruncatedInnerProductExponent … SQ S`, and since
   `SQ` is the full set of simple relative roots these are the forms
   `truncatedInnerProductExponent … S` of the absolute statement; so `P` lies in
   `IsPolyExpWithin A l` (`IsPolyExpWithin.mono_exponents`).
4. `e` maps `M_Q(F) ∩ M_Q(𝔸)¹` onto `G(F) ∩ G(𝔸)¹` (`normOnePointsIso_rational`), so it induces
   a measurable equivalence `E` of the quotients (`LeftCosetSpace.measurableEquivOfMulEquiv`)
   that carries the quotient measure of `μM` to the quotient measure `μQ` of `μ₁`
   (`LeftCosetSpace.measurePreserving_discreteQuotientMeasure`).
5. Let `Φ(y) = Λ^t φ(y) · conj(Λ^t ψ(y))` on `G(𝔸)`. It is left `G(F)`-invariant
   (`Idempotence.truncation_rational_mul`). On `G(𝔸)¹`, `normOneTruncation` applied to the
   restriction of a form agrees with `truncation` (`normOneTruncation_restrict`), so the
   integrand of the absolute statement is `q ↦ Φ(q.out)`. Change of variables along `E`
   (`MeasurePreserving.integral_comp'`) turns its integral into the integral of
   `q ↦ Φ((E q).out)` over `M_Q(F) \ M_Q(𝔸)¹`.
6. For `q` in the Levi quotient, the representative `(E q).out` and the image `e(q.out)` lie in
   the same coset of `G(F) ∩ G(𝔸)¹`, so by the invariance of `Φ` the integrand is `Φ(e(q.out))`.
   By `relativeTruncation_simpleFinset` this is the integrand
   `Λ^{t,Q} φ(q.out · 1) · conj(Λ^{t,Q} ψ(q.out · 1))` of the relative statement, whose integral
   is `P t` for every `t` whose simple roots exceed `c₀`.
