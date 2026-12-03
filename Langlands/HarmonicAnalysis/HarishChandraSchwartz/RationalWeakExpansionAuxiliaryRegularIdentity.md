# Dual-identity data at one Weyl index at a factor-regular twist

This module proves `averageTestDualIdentity_of_cFactorRegularAt`. At one Weyl index (normalizer
point `n`) and one unitary twist `z` at which both signed continued c-factors of `n` are regular
(`CFactorRegularAt`), it shows that the lower coefficients of every extension of the c-function
satisfy `AverageTestDualIdentity`. The statement of
`WeakExpansionRegularTestVectorDataOnStatement` (module
`RationalWeakExpansionRegularTestVectorData`) asks for this property at each index.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- In the proof of V.1.1 (4), printed p. 292 (one-based PDF p. 58), contraction by a split-component
  element gives the scalar in the Jacquet pairing for a dual section supported in `P'(Ū' ∩ K)`.

The Library derives the dual identity at one Weyl index by comparing the intertwining integrals
at parameters where they converge and continuing the resulting identity (module
`RationalWeakExpansionAuxiliaryContinuation`). The continuation uses the rationality of the
intertwining integrals (Théorème IV.1.1, printed p. 278, one-based PDF p. 44).

## Setting

- `π` is an irreducible admissible representation of `M_I(F)`, square integrable modulo the split
  centre `A_{M_I}(F)` for a Haar measure `mu` on the quotient (`hsq`).
- `K` is a compact open subgroup of `G(F)` that is a special vertex compact subgroup
  (`hspec`). It contains the normalizer point `n` (`hnK`), and `G(F) = P_∅(F) K` (`hPK`).
- `PM` is a lower density package whose compact open subgroup `K'` of `M_{I'}(F)` equals
  `K ∩ M_{I'}(F)` (`hKL`, through `leviSchemeCompact`).
- `B` is a compact open normal basis below `K0` (`hB`) and `A` is a split component of `M_{I'}`
  compatible with the standard one (`hA`). Both are parameters of `AverageTestDualIdentity`.
- `C : CExtensionAt … z` is an extension of the c-function at `z`.
- The lower induced representation `τ_L(z)` of `M_{I'}(F)` (`lowerInducedLeviRepresentation`) is
  admissible (`hadm`) and irreducible (`hirr`), and the split component `A(F)` acts on it by a
  unitary character (`hscalar`). At regular twists these properties hold by
  `lowerInducedLevi_family_of_regular`.
- `hreg : CFactorRegularAt … z`: the positive factor (cocharacter `ζ'`, inducing representation
  `π`) is regular at the ambient parameter `x(z)` and the negative factor (cocharacter `-ζ'`,
  inducing representation the smooth dual of `π`) is regular at `x(z)⁻¹`.

## The statement

The lower coefficient at `z` is

`L(v, ℓ, m) = lowerCompactCoefficient … z (C.value ((compactTensor z).symm (v ⊗ ℓ))) m`.

The equivalence `compactTensor z = rationalCompactCoefficientTensorEquiv … z` sends the
fixed `ProductInducedCompactPicture` to the tensor product of the induced representation and
its smooth dual. Its inverse puts the induced tensor in the domain of `C.value`.
The function `L` satisfies `AverageTestDualIdentity hB hA` for the normalized induction of
the twist of `π` by `z`, along `leviRationalPointHomeomorph`.

## Proof

1. `hreg` provides continued pairs `ppos` and `pneg` of the positive and negative factors,
   regular at `x(z)` and at `x(z)⁻¹`.
2. The coefficient module of `π` is simple, so its underlying vector space and that of the
   conjugate on the Levi of `ψ₊` have a nonzero vector. Take a nonzero smooth functional `x̌`
   on that conjugate using `exists_conjugateDual_ne_zero`.
3. Choose an identity neighbourhood `W_x` such that `x̌` is fixed by the Levi projections of
   `P(ψ₊) ∩ Q` for every open subgroup `Q ⊆ W_x` (`exists_nhds_dualConjugate_fixed`). Choose an
   identity neighbourhood `W_δ` on whose trace on `M_{I'}(F)` the modulus `δ_{U'}` is `1`
   (`exists_nhds_standardRadicalModulus`). Choose a member `K₂` of the basis `B`.
4. The set `K ∩ K₂ ∩ W_x ∩ W_δ` is an identity neighbourhood. It contains a compact open outer
   test subgroup `Q` for `ζ'` (`exists_isOuterTestSubgroup`, using that `G` is smooth). Then `Q ≤ K`,
   `Q ≤ K0`, `x̌` is fixed by the projections of `P(ψ₊) ∩ Q`, `δ_{U'}` is trivial on
   `Q ∩ M_{I'}(F)`, and every point of `Q` factors as `ū (m u')` as in `outerTestSubgroup_factor`.
5. The section `t` from `exists_lowerTestSection` takes the value
   `dualConjugateLinearEquiv … π.obj x̌` on the lower test subgroup. This value at `1` is nonzero because
   `x̌ ≠ 0` and `dualConjugateLinearEquiv` is injective.
6. A nonempty open set `D` of convergent and irreducible parameters exists (`exists_goodDomain`).
   Its hypothesis, that the convergence domain of the test-vector chain has nonempty interior,
   is `chainDomain_interior_nonempty_of_squareIntegrable`.
7. Points of `K'` map into `K` (`lowerPointHom_mem_iff`). Points of `Q` in the Levi of `ζ'` come
   from `K'` (`exists_lower_of_mem_levi`). Points of `P(ζ') ∩ K` differ from a point of `K'` by a
   point of `U(ζ')` (`exists_lower_of_mem_parabolic`, with `hasParabolicFactorization_of_special`).
8. `averageTestDualIdentity_of_lowerTest` gives the conclusion. Its dual-identity hypothesis is
   `pairing_continuedFactor_of_goodDomain` with `c₀ = 1`. The squared-modulus hypotheses of the
   latter are `squaredModulus_of_centralSplitTorusCharacter` for the three relevant pairs of
   cocharacters. Its splitting hypotheses are `splitsAlong_of_special` for the same pairs.
