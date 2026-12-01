# The component maps of the weak constant term at the regular points of the signed c-factors

In the proof of Waldspurger's Proposition V.1.1 (assertion (1), printed p. 289), each Weyl index
`s` gives:

- an irreducible representation `τ_s = I^{M'}_{M'∩s·P}(sω)` of `M'(F)`;
- an `M'`-map `v ↦ v_s` from the Jacquet module of the induced representation along `P'` to
  `τ_s`;
- an `M'`-map `v̌ ↦ v̌_s` from the Jacquet module of its contragredient along `P̄'` to the
  contragredient of `τ_s`.

Here `v_s(m') = δ_{P'}(m')^{-1/2} (J_{P_s|s·P}(sω) λ(s) v)(m')` and
`v̌_s(m') = δ_{P̄'}(m')^{-1/2} (J_{P̃_s|s·P}(sω̌) λ(s) v̌)(m')`, where `λ(s)` is left translation
by `s`. The operator `c_{P'|P}(s, ω)` (printed pp. 288–289) sends `v ⊗ v̌` to `γ(G|M')^{-1}` times
the tensor `J_{P_s|s·P}(sω) λ(s) v ⊗ J_{P̃_s|s·P}(sω̌) λ(s) v̌` of the two translated auxiliary
intertwiners, an element of the outer induced space on `G × G`. Under induction in stages, the
value of this element at `(1, 1)` is `γ(G|M')^{-1} v_s ⊗ v̌_s`. Accordingly, the comparison on
printed p. 290, taken at `g₁ = g₂ = 1`, says that the lower coefficient of the c-value at `m'` is
`γ(G|M')^{-1} ⟨τ_s(m') v_s, v̌_s⟩`. Equivalently, the `M'`-invariant pairing of `v̌_s` with
`τ_s(m') v_s` is `γ(G|M')` times that lower coefficient; this is the form used in Lean.
Waldspurger notes that the `τ_s` are irreducible and pairwise non-isomorphic (Propositions IV.2.2
and III.4.1) with unitary central characters, and that both maps are nonzero (Proposition
IV.2.2). The source is
Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
J. Inst. Math. Jussieu 2 (2003).

This module proves `WeakJacquetRegularMapsOnStatement … Q` (module
`RationalWeakExpansionRegularDecompositionSteps`), the Lean form of these facts, for every set `Q`
of unitary twists at which both signed continued c-factors of every Weyl index are regular (the
two parts of `CFactorRegularAt`). The conclusion of that statement is asserted, under its
hypotheses, at the twists `χ` that are regular for the normalizer
(`χ ∈ regularUnitaryTwists i ν I π.obj`) and satisfy `Q χ`; normalizer
regularity stays a premise, separate from the regularity of the factors. The regularity of the
factors replaces clause (ii) of Proposition IV.2.2 (printed p. 284), which Waldspurger uses for
the regularity of `c_{P'|P}(s, ω)` and the nonvanishing of the maps: here the maps are built from
continued intertwiners that are regular at the point, and their nonvanishing is proved from that
regularity. These signed continued c-factors are not the full operator `c_{P'|P}(s, ·)` between the
product compact pictures. Regular extensions of the full operator (`CExtensionAt`, module
`RationalWeakExpansionRegularPointInputs`) are a separate input: the maps statement quantifies over
them, and their values enter the coefficient identity. Clause (i) of Proposition IV.2.2, the
irreducibility of `τ_s`, is still used, in its dynamic form inside `M'` (step 1 of the proof
below).

## Setting

The variables are those of `RationalWeakExpansionCValueVectorForm`. `G` is connected reductive
over a nonarchimedean local field `F`, `i` a maximal split torus and `ν` a generic cocharacter.
`I` and `I'` are simple-root sets, `ζ` a standard cocharacter of `I` and `ζ'` a standard
cocharacter of `I'`. `n` is a normalizer point with `n M_I n⁻¹ ⊂ M_{I'}`, `K` a compact open
subgroup of `G(F)` in Iwasawa position with respect to the minimal standard parabolic, and `π` an
irreducible admissible representation of `M(F) = M_I(F)`. `PM` is a lower density package. For a
unitary unramified character `z` of `M(F)`, `x = Φ⁻¹ z` is its transported parameter. `γ` is the
source gamma `RationalDynamicSource.gammaReal (CommGroupScheme.groupHom ζ' ≫ i) K hK` of the
cocharacter `i ∘ ζ'` of `G`, Waldspurger's `γ(G|M')`, as a complex number.

## Declarations

- `gammaReal_complex_ne_zero`: `γ ≠ 0`, because the source gamma of a smooth group is positive
  (`RationalDynamicSource.gammaReal_pos_of_smooth`).
- `regularForwardJacquetMap_coefficient`: the coefficient identity for one Weyl index. Fix
  - a split component `sc` of `M`;
  - the equality `hKL` of the compact subgroup of `PM` with `K ∩ M'(F)`;
  - an extension `C : CExtensionAt … PM z` of the full operator `c_{P'|P}(s, ·)`
    (`lowerCompactCFamily`) on the product compact pictures, regular at `z`. It consists of a
    polynomial numerator `N` and a regular denominator `d` with `d(z) ≠ 0`, such that `N` is `d`
    times `c_{P'|P}(s, ·)` on the interior of the convergence domain. Its value at `z` is
    `C.value = d(z)⁻¹ N(z)`;
  - two separately supplied regular continued pairs: a positive continued pair `ppos` regular at
    `par₊ x` and a negative continued pair `pneg` regular at `par₋ x⁻¹`.

  Let `φ` be a linear form on the lower induced representation
  `lowerInducedRepresentation … π z` such that, for every vector `w`,
  `φ w = ∫_{K'} ⟨A₋(z, ℓ)(k), w(k)⟩ dk`, with the compact probability measure
  `CompactInduction.measure K' hK'`. Here `A₋(z, ℓ)` is the dual lower transport of the
  descended map of the negative continued intertwiner at the dual source transport of `ℓ`, as in
  `cValueTensorCoefficient_vectorForm`. Then, for every `v`, `ℓ` and `m' ∈ M'(F)`,

  `φ (τ(m') (regularForwardJacquetMap … ppos (class of v))) = γ · lowerCompactCoefficient … PM z (C.value ((compactTensor z)⁻¹ (v ⊗ ℓ))) m'`,

  where `τ = lowerInducedLeviRepresentation … π z` and `m'` acts through
  `leviRationalPointHomeomorph i ν I'`.
- `weakJacquetRegularMapsOn_of_cFactorRegular`: for a family of representatives `R`, lower
  density packages `PM s`, a set `Q` of unitary twists and the hypothesis
  `hQ : ∀ z, Q z → ∀ s, CFactorRegularAt … (R.normalizer s) (R.levi_le s) K hKc hPK π z`, the
  statement `WeakJacquetRegularMapsOnStatement … R PM Q` holds. Its conclusion concerns the
  twists `χ ∈ regularUnitaryTwists i ν I π.obj` with `Q χ`, under the hypotheses of the
  statement. It holds for every family `C s : CExtensionAt … (PM s) χ` of extensions of the full
  operators `c_{P'|P}(s, ·)`, regular at `χ`. No hypothesis beyond those of the statement and
  `hQ` is needed.

## Proofs

`regularForwardJacquetMap_coefficient`:

1. `regularForwardJacquetMap_mk` evaluates the forward map on the class of `v` as the vector
   `A₊(z, v)`, the lower transport of the descended map of the positive continued intertwiner at
   the source transport of `v`. The action of `lowerInducedLeviRepresentation` at the image of
   `m` under `leviRationalPointHomeomorph i ν I'` is the action of the lower induced
   representation at `m`, because the homeomorphism's inverse cancels it. So the left side is
   `φ` of the translate of `A₊(z, v)` by `m`.
2. The hypothesis on `φ` turns this into the `K'`-integral of the pairing of `A₋(z, ℓ)(k)` with
   `A₊(z, v)(k m)`.
3. `cValueTensorCoefficient_vectorForm` says that the lower coefficient at `m` is `γ⁻¹` times
   this integral. Multiplying by `γ` and using `γ γ⁻¹ = 1` (`gammaReal_complex_ne_zero`) gives
   the identity.

`weakJacquetRegularMapsOn_of_cFactorRegular`: introduce the hypotheses of the maps statement,
up to the regular unitary twist `χ` with `Q χ`, the extensions `C s` of the full operators and the
Casselman pairing data `D`. Then:

1. `lowerInducedLevi_family_of_regular` (module `RationalWeakExpansionLowerInducedLevi`), applied
   to `lowerInducedRegular` (module `RationalWeakExpansionLowerInducedRegularProof`) and to the
   square integrability of `π`, shows the following. The representations
   `τ_s = lowerInducedLeviRepresentation … (R.normalizer s) … π χ` are admissible, irreducible
   and pairwise inequivalent. There are characters `ψ_s` of `A(F)` of absolute value `1` with
   `τ_s(j a) = ψ_s(a)`. The irreducibility is the dynamic form of Waldspurger IV.2.2(i) in `M'`:
   `lowerInducedRegular` obtains it from
   `DynamicRegularUnitaryInduction.normalizedInduction_isIrreducible_of_unitary_regular` (module
   `Langlands.Representation.Plancherel.DynamicRegularUnitaryInduction`), applied to the lower
   representation at the normalizer-regular twist `χ`.
2. `hQ χ` gives, for every `s`, a positive continued pair `ppos s` regular at `par₊ x` and a
   negative continued pair `pneg s` regular at `par₋ x⁻¹` (the two parts of `CFactorRegularAt`).
3. `α_s` is `regularForwardJacquetMap` for `ppos s`. `β_s` is `oppositeContinuedFactor` (module
   `RationalWeakContinuedFactorOpposite`) for `pneg s`, the compact subgroup `K'` of `PM s` with
   its compactness and Iwasawa factorization, and the normalizer property `D.hMN` of the
   Casselman pairing data. Both are nonzero by `regularForwardJacquetMap_ne_zero` and
   `oppositeContinuedFactor_ne_zero`; these continued-intertwiner lemmas take the place of the
   nonvanishing that Waldspurger draws from IV.2.2(ii).
4. For the coefficient identity, apply `regularForwardJacquetMap_coefficient` with `C = C s`,
   the pairs `ppos s` and `pneg s`, and `φ = β_s(class of ℓ)`. Its integral formula is
   `oppositeContinuedFactor_mk`, and the equality `hKL` is the lower part of the source
   normalization `hN s`.

## Implementation notes

The declarations raise `maxHeartbeats` to four or eight million, since each elaborated
application of the descended continued factor unfolds the Levi group scheme. The two families of
continued pairs are obtained with `choose` from the two parts of `CFactorRegularAt`.
