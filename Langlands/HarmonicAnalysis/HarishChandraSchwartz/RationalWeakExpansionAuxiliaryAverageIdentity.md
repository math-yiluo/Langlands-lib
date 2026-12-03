# Dual-identity data at one Weyl index from a lower test section

This module proves `averageTestDualIdentity_of_lowerTest`. At one Weyl index (normalizer point
`n`) and one unitary twist `z`, it derives `AverageTestDualIdentity` for the lower coefficients of
an extension `C` of the c-function from two inputs. The first is the dual identity for the
continued compact factors at the averages over an open compact subgroup `Q`. The second is a
nonzero compact-picture section `t` of the lower induction of the smooth dual of `π`.

The module combines three earlier results:

- the abstract criterion `averageTestDualIdentity_of_oppositeMap` (module
  `Langlands.Representation.Jacquet.StandardAverageTestTransfer`);
- the coefficient identity `regularForwardJacquetMap_coefficient` (module
  `RationalWeakExpansionMapsOn`);
- the computation of the opposite map at the test functional,
  `oppositeDualMap_lowerTest_of_pairing` (module `RationalWeakExpansionAuxiliaryOppositeIdentity`).

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- The proof of Proposition V.1.1 (1), printed p. 289 (one-based PDF p. 55), gives the component
  maps `v ↦ v_s` (through the Jacquet module along `P'`) and `v̌ ↦ v̌_s` (through the opposite
  Jacquet module of the contragredient). The coefficient identity on p. 290 relates these maps
  to the c-operator by `ϕ_s(m') = γ(G|M')⁻¹ ⟨π_s(m') v_s, v̌_s⟩`.
- In the nested case of V.1.1 (4), printed p. 292 (one-based PDF p. 58), the Jacquet pairing
  is computed using a dual section supported in `P'(Ū' ∩ K)` and the value of its opposite
  intertwiner at `1`.

The source does not state this lemma. It packages the comparison used for (4) at one Weyl index
in the form `AverageTestDualIdentity`. That form is what the statement
`WeakExpansionRegularTestVectorDataOnStatement` (module
`RationalWeakExpansionRegularTestVectorData`) asks for at each index. The source proves (4)
through asymptotics. The dual identity assumed here is instead obtained at parameters where the
intertwining integrals converge and continued in the parameter (modules
`RationalWeakExpansionAuxiliaryContinuation` and `RationalWeakExpansionAuxiliaryCompactIdentity`).

## Setting

- `K' = lowerK … PM` is the compact open subgroup of the lower ambient group carried by the lower
  density package `PM`, with its compactness and Iwasawa factorization (`lowerK_isCompact`,
  `lowerPackage_iwasawa`). `hKL` identifies it with `leviSchemeCompact K`.
- `τ_L(z) = lowerInducedLeviRepresentation … n hn π z` is the lower induced representation,
  viewed as a representation of the standard Levi points `M'(F)` through
  `leviRationalPointHomeomorph`. It is assumed admissible (`hadm`) and irreducible (`hirr`), with
  the split component acting by a unitary character (`hscalar`). At regular twists these
  properties hold by `lowerInducedLevi_family_of_regular`.
- `ppos` and `pneg` are continued pairs regular at `x(z)` and at `x(z)⁻¹`; `α` is the forward
  component map `regularForwardJacquetMap` for `ppos`, and `oppositeDualMap` is built from `pneg`.
- `Q` is an open compact subgroup with `Q ≤ K` and `Q ≤ K0`. Every point of `Q` is a product
  `ū (m u')` with `ū` in the opposite radical `N̄'`, `m ∈ Q ∩ M'(F)`, `u'` in the radical `U'` and
  `m u' ∈ Q` (`hQfac`). The modulus `δ_{U'}` (`standardRadicalModulus`) is trivial on
  `Q ∩ M'(F)` (`hQδ`).
- `t ≠ 0` is a compact-picture section of the lower induction of the smooth dual of `π`, and
  `w = lowerTestFunctional z t`.

## The statement

Assume the dual identity `hΓ`: for every section `b̌` of the compact picture of the
contragredient with `⟨s', b̌⟩_K = ⟨C₊ (E_Q s'), δ t⟩_{K'}` for all `s'`,

`γ⁻¹ ⟨C₊ s, δ (C₋ b̌)⟩_{K'} = ⟨C₊ s, δ t⟩_{K'}` for every `s`.

Here `C₊` and `C₋` are the continued compact factors (`cFactorContinuedOnCompact`) at `x(z)` and
`x(z)⁻¹`. The map `δ` is the compact-picture equivalence from induction of the transported smooth
dual to induction of the smooth dual of the transported representation. The map `E_Q` is
`compactFixedAverage` and `γ` is the source gamma. For every extension `C : CExtensionAt … z`
the lower coefficient is

`L(v, ℓ, m) = lowerCompactCoefficient … z (C.value ((compactTensor z).symm (v ⊗ ℓ))) m`.

Here `compactTensor z = rationalCompactCoefficientTensorEquiv … z` takes the fixed
`ProductInducedCompactPicture` to the tensor product of the induced representation and its
smooth dual. Its inverse puts the induced tensor in the domain of `C.value`.
The function `L` satisfies `AverageTestDualIdentity hB hA` for the induced representation along
`leviRationalPointHomeomorph`. The data are `σ = τ_L(z)`, `E = α ∘ mk` (the Jacquet projection
along `U'` followed by `α`), and the separating set `S = {w}`.

## Proof

The criterion `averageTestDualIdentity_of_oppositeMap` is applied with the following inputs.

- `σ` is `τ_L(z)` as a smooth representation. It is smooth because the lower induced
  representation is smooth and `leviRationalPointHomeomorph` is continuous (`isSmooth_comp`).
- The covariance of `E` under `P'(F)` is `jacquetComp_covariant`.
- `E` is surjective. The Jacquet projection is surjective (`Jacquet.mk_surjective`). The map `α` is
  a nonzero intertwining map (`regularForwardJacquetMap_ne_zero`) into the irreducible `τ_L(z)`,
  hence surjective (`Representation.IsIrreducible.surjective_or_eq_zero`).
- `D = oppositeDualMap` is invariant under `N̄'` (`oppositeDualMap_radical`). It is covariant
  under `M'(F)` with the factor `c(m)` given by the inverse half modulus of `U'`
  (`oppositeDualMap_levi`).
- `g = γ` is nonzero (`gammaReal_complex_ne_zero`).
- The coefficient identity `D(ℓ)(σ(m) E(v)) = γ L(v, ℓ, m)` is
  `regularForwardJacquetMap_coefficient`. The linear form there is `D(ℓ)`, written as a
  `K'`-integral by `oppositeContinuedFactor_mk_eq` and `oppositeContinuedFactor_mk`.
- `w ≠ 0` because `t ≠ 0` (`lowerTestFunctional_ne_zero`).
- On `Q ∩ M'(F)` both the half modulus `δ_{U'}^{1/2}` and `c` equal `1`, because `δ_{U'}` is
  trivial there (`Jacquet.inverseHalfCharacter_apply`).
- `ℓ_Q` is `compactAverageTestFunctional`, the functional `f ↦ w(E(e_Q f))` with
  `e_Q = Compact.averageMap` on the induced representation.
- The identity `D(ℓ_Q)(E v) = γ w(E v)` is `oppositeDualMap_lowerTest_of_pairing` applied to `hΓ`.
