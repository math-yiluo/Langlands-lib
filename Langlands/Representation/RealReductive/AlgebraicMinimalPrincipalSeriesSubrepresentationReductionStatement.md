# The algebraic subrepresentation theorem from its inputs

`AlgebraicMinimalPrincipalSeriesSubrepresentationReductionStatement` is the
implication from three statements to the algebraic subrepresentation theorem
`AlgebraicMinimalPrincipalSeriesSubrepresentationStatement` (S5.3a of the
[real reductive groups design note](../../../notes/representation/real-reductive-groups-design.md)).
That conclusion says: for a linear real reductive group of inner type and a
fixed minimal parabolic pair `P = M A N`, every irreducible `(𝔤_ℂ, K)`-module
`X` on which `Z(𝔤_ℂ)` acts by a specified character embeds, by an injective
linear map intertwining both the `K`-action and the Lie action, into the
smooth `K`-finite module of a principal series induced from finite-dimensional
irreducible unitary data `(σ, ν)` of `P`.

The three hypotheses are:

* `CasselmanNilradicalQuotientStatement`: for a minimal parabolic pair in inner
  type, a nonzero finitely generated admissible `(𝔤_ℂ, K)`-module `X` has a
  finite-dimensional nonzero quotient `X ⧸ 𝔫_ℂ X`;
* `CentralCharacterAdmissibilityStatement`: a finitely generated module on
  which `Z(𝔤_ℂ)` acts by a character is admissible;
* `MinimalPrincipalSeriesFrobeniusStatement`: let `S` be a linear map from `X`
  to the space of an inducing representation `σ` that kills `𝔫 X`,
  intertwines `M ∩ K` with `σ`, and on which `H ∈ 𝔞` acts by `(ν + ρ)(H)`.
  Then for every Harish-Chandra module `W` of the principal series of
  `(σ, ν)` there is an intertwiner `T` from `X` to `W` with
  `T(x)(k) = S(k⁻¹ x)` for almost every `k ∈ K`.

The universes `u` (the ambient algebra), `v` (the group) and `w` (the space of
`X`) are common to all four statements. The universe `w'` of the inducing space
occurs only in the Frobenius statement and in the conclusion, and is
independent of `w`.

`OsborneFiniteGenerationStatement` (Wallach's Corollary 3.7.2) is not a
separate hypothesis. It asserts that `X` is finitely generated over `U(𝔫_ℂ)`;
the images of such generators span `X ⧸ 𝔫_ℂ X` over `ℂ`, which is how the
finite-dimensionality half of `CasselmanNilradicalQuotientStatement` follows
from it. The implication here uses only that finite-dimensionality.

Source — Nolan R. Wallach, *Real Reductive Groups I*, Academic Press, 1988.
The first paragraph of 3.8.3, printed p. 98, observes that Theorem 3.8.3
combined with Lemma 3.8.2 (Frobenius reciprocity) and Corollary 3.7.2
(Osborne) shows that every irreducible `(𝔤, K)`-module is equivalent to a
subrepresentation of some principal series. Wallach's induced representation
is parametrized by `(σ, μ)` with `𝔞` acting on the quotient by `μ + ρ`; his
`μ` is the exponent `ν` of the Library's `MinimalPrincipalSeriesData`.
Admissibility of an irreducible module is Corollary 3.4.8, p. 84, which
Wallach deduces from Corollary 3.4.7: that corollary needs `Z_G(𝔤_ℂ) v` to be
finite-dimensional for every `v`, and a scalar action of the centre supplies
this. In the implication, `CentralCharacterAdmissibilityStatement` is that
specialization of Corollary 3.4.7, applied to the irreducible module.

In outline:

1. An irreducible `X` is generated over `U(𝔤_ℂ)` by a basis of the
   finite-dimensional span of the `K`-orbit of any nonzero vector, so it is
   finitely generated.
2. By the central character and `CentralCharacterAdmissibilityStatement`, `X`
   is admissible.
3. By `CasselmanNilradicalQuotientStatement`, `X ⧸ 𝔫_ℂ X` is finite-dimensional
   and nonzero.
4. `M` and `𝔞` act on this quotient with commuting actions. An irreducible
   quotient of it gives an irreducible representation `σ` of `M`, which is
   compact for a minimal pair and hence unitary for an averaged inner product.
   On it each `H ∈ 𝔞` acts by a scalar `μ(H)`, and the exponent is
   `ν = μ - ρ`.
5. The Library's existence theorem for Harish-Chandra modules supplies a
   Harish-Chandra module `W` of the principal series of `(σ, ν)`, and the
   Frobenius statement gives an intertwiner `T` from `X` to `W`. For some `x`
   the continuous function `k ↦ S(k⁻¹ x)` is nonzero at the identity, so `T`
   is nonzero because Haar measure charges every open set. Its kernel is
   stable under `K` and `𝔤_ℂ`, hence zero by irreducibility.
