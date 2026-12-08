# Nonvanishing of the normalized long intertwining operator from its factorization

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingReduction`
proves that the nonvanishing of the normalized long intertwining operator of Kazhdan and Patterson
at an exceptional point (`KPExceptionalLongIntertwinerNonvanishingStatement`) follows from the
factorization of the long intertwining integral near that point
(`KPExceptionalLongIntertwinerFactorizationStatement`). The factorization statement is a
hypothesis here; the module does not prove it. The pages of these two statements and of
`KPExceptionalResidueStatement` describe the setting and the notation.

## Declarations

Private lemmas on local denominators (`HasLocalDenominators`, module
`Langlands.Analysis.Meromorphic.ContinuationUniqueness`), in the namespace
`Langlands.Analysis.Meromorphic`, for scalar functions on a complex normed space:

- local denominators pass to smaller domains of holomorphy;
- products and finite products (over a `Finset`) of functions with local denominators have local
  denominators: the denominators and numerators are multiplied on a ball inside both
  neighbourhoods, and the product of the denominators does not vanish identically there by
  `exists_mul_ne_zero_of_isOpen_subset`;
- a function complex differentiable on an open set `Ω` has local denominators on `Ω` (denominator
  `1`);
- a function meromorphic in the sense of `IsMeromorphicOn` has local denominators everywhere, with
  its domain of holomorphy (`isMeromorphicOn_iff`);
- for `Λ` meromorphic on `ℂ`, `i ≠ j` and `n ≠ 0`, the function `ν ↦ Λ (a + n(νᵢ - νⱼ))` on
  `ℂ^r` has local denominators everywhere, with domain the `ν` at which `Λ` is analytic at
  `a + n(νᵢ - νⱼ)`. Near `t`, with `s₀ = a + n(tᵢ - tⱼ)` and `(s - s₀)^m Λ(s)` analytic at `s₀`,
  the denominator is `(a + n(νᵢ - νⱼ) - s₀)^m` and the numerator is that analytic function at
  `a + n(νᵢ - νⱼ)`, on a ball around `t`; the denominator does not vanish at `t + (δ/2) eᵢ`.

In the namespace `Langlands.KazhdanPatterson`:

- a private lemma: a product `∏_{p ∈ S} Λ p.1 p.2 (z p ν)` with continuous `z p` is continuous at
  every `ν` at which each factor is analytic;
- `kpWeil_longIntertwinerNonvanishing_of_factorization`: for the cover built from the Hilbert
  symbol of Kazhdan and Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, under the
  compatibility `hcoeff` of the Steinberg coefficients with the Hilbert pairing), with arbitrary
  topologies on the local extensions satisfying `hOpen` and `hπ`, a lift `σ` of the rational
  points, a character `ε` and a measure `μ`,
  `KPExceptionalLongIntertwinerFactorizationProperties` implies
  `KPExceptionalLongIntertwinerNonvanishingProperties`;
- `KPExceptionalLongIntertwinerNonvanishingReduction`: the proposition that
  `KPExceptionalLongIntertwinerFactorizationStatement` implies
  `KPExceptionalLongIntertwinerNonvanishingStatement`, at the same universe level;
- `kpExceptionalLongIntertwinerNonvanishingReduction`: its proof, which applies
  `kpWeil_longIntertwinerNonvanishing_of_factorization` to the data of the statement.

## The proof

Proof of `kpWeil_longIntertwinerNonvanishing_of_factorization`. Let `ω`, `l`, `χ`, `Λ`, `Iw`,
`U` and `Ĩ` be as in `KPExceptionalLongIntertwinerNonvanishingProperties`. Write `Pos` for the
pairs `i < j`, `z_{ij}(ν) = n(νᵢ - νⱼ)`, `G₀` for the `ν` at which every `Λ i j` is analytic at
`z_{ij}(ν)` and `G₁` for those at which every `Λ i j` is analytic at `1 + z_{ij}(ν)`; both are open
and dense (`isOpen_setOf_forall_analyticAt_affine`, `dense_setOf_forall_analyticAt_affine`).
The factorization hypothesis gives `f ∈ 𝓕₀(ω)`, a flat family `F`, a point `g` with Iwasawa
diagonal `t`, a preconnected open `Ω ∋ 0` with a dominant point `ν₀ ∈ Ω`, and `E` holomorphic on
`Ω` with `E 0 ≠ 0`. The meromorphy hypothesis on `Iw` at `f` and `g` makes `U` open and dense and
`ν ↦ Iw ν f g` holomorphic on `U`.

1. *Continuation.* Let `Φ₁ ν = (∏_{Pos} Λ i j (1 + z_{ij}(ν))) · Iw ν f g` on `U ∩ G₁` and
   `Φ₂ ν = (∏_{Pos} Λ i j (z_{ij}(ν))) · E ν` on `Ω ∩ G₀`. Both are continuous there and, by the
   lemmas above, have local denominators at every point of `Ω`; both domains are open and dense in
   `Ω`. Near `ν₀` the dominant parameters form an open set (`isOpen_setOf_isKPEisensteinDominant`).
   At a dominant `x ∈ Ω` in both domains, the factorization identity and the chamber formula of
   `Iw` (`I_{w₀} (F x) g = borelHeightCharacter (w₀x) t · Iw x f g`) give
   `borelHeightCharacter (w₀x) t · Φ₁ x = borelHeightCharacter (w₀x) t · Φ₂ x`, and the height
   character does not vanish (`borelHeightCharacter_ne_zero`). Uniqueness of meromorphic
   continuation (`eq_of_hasLocalDenominators`) then gives `Φ₁ = Φ₂` on `Ω ∩ U ∩ G₁ ∩ G₀`.
2. *The limit.* By `kpWeil_tendsto_normalizingProduct`,
   `∏_{Pos} Λ i j (1 + z_{ij}(ν))` tends to a real `a > 0` as `ν → 0` through `G₁`. For each
   `i < j` the reciprocal of `Λ i j` agrees near `0` with a function analytic at `0`
   (`IsKPAdelicExceptionalCharacter.exists_analyticAt_inv_completedLFunction`), so
   `Λ i j (z_{ij}(ν)) ≠ 0` for `ν` near `0` at which it is analytic
   (`eventually_ne_zero_of_eq_inv`). Let `Dom` be the points of `U` at which every `Λ i j` is
   analytic at `z_{ij}(ν)`, the domain of the filter in `IsKPExceptionalResidue`. For `ν ∈ Dom ∩ G₁`
   close to `0`, step 1 gives
   `(∏_{Pos} Λ i j (z_{ij}(ν)))⁻¹ · Iw ν f g = (∏_{Pos} Λ i j (1 + z_{ij}(ν)))⁻¹ · E ν`,
   and the right side tends to `a⁻¹ · E 0` as `ν → 0` through `Dom ∩ G₁`.
3. *Identification.* `Dom ∩ G₁` is dense, so the filter of `ν → 0` through it is nontrivial. The
   residue property `IsKPExceptionalResidue` of `Ĩ` gives the limit `Ĩ f g` of the left side along
   the larger filter through `Dom`, hence along `Dom ∩ G₁`. By uniqueness of limits
   `Ĩ f g = a⁻¹ · E 0 ≠ 0`, so `Ĩ f ≠ 0`.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
  page − 33. §II.1, printed pp. 109–114 (PDF pp. 76–81): the isomorphisms between the first and
  second realizations (p. 109), the factorization of the intertwining operators (Proposition
  II.1.2), their normalization by the L-functions of the root characters, and the normalized long
  intertwining operator `Ĩ_{w₀}` at an exceptional point. Kazhdan and Patterson deduce the
  nonvanishing of `Ĩ_{w₀}` from the factorization; the module carries out this deduction, with the
  continuation and the limit made explicit. Their factorization concerns the second realization;
  the premise `KPExceptionalLongIntertwinerFactorizationStatement` concerns the first realization
  `𝓕₀(ω)` and is obtained from it through the isomorphism of p. 109 (see that statement's page).
