# Extending a Heisenberg-type representation with prescribed fixed vectors

This module solves an abstract extension problem. A subgroup `J` of a group `G` normalizes a
subgroup `J₁ ≤ J`. The representation `η` of `J₁` is of Heisenberg type over a character `θ` of
`H₁` (`IsHeisenbergPair`, from the module
`Langlands.BushnellKutzko.MaximalOrderBetaExtension.FixedVectors`). The module constructs a
representation `κ` of `J` that extends `η`. Moreover `κ(J ∩ U)` fixes the vectors
`η^{J₁ ∩ U}`, and `κ(J ∩ L)` fixes `η^{J₁ ∩ L}`, for an Iwahori-type factorization
`J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)`. These two fixed-vector conditions are the hypotheses `hκU` and
`hκL` of `mem_representationSelfIntertwining_of_isContracting` in the module
`Langlands.BushnellKutzko.MaximalOrderBetaExtension.ContractingIntertwining`.

In the intended application, `G = Aut_F(V)`, `J = J(β, 𝔄)`, `J₁ = J¹(β, 𝔄)`, `H₁ = H¹(β, 𝔄)`, and
`L`, `M`, `U` are the lower unipotent, Levi and upper unipotent subgroups attached to an ordered
decomposition of `V` into `F[β]`-lines. The subgroup `P = (J ∩ U) J₁` is then the group
`U¹(𝔅_m) J¹(β, 𝔄)` of Bushnell–Kutzko (1993), (5.1.14), printed p. 163, for a minimal order
`𝔅_m`. This module states and proves only the abstract result.

## Definitions

- `IsNormalizingOperator η g S`: `S ∘ η(j) = η(j') ∘ S` whenever `j, j' ∈ J₁` and `j' = g j g⁻¹`.
  If a representation `κ` of a group containing `g` extends `η`, then `κ(g)` is such an operator
  (`isNormalizingOperator_of_extension`).
- `normalizedOperator η U u`: a normalizing operator for `u` that is the identity on
  `η^{J₁ ∩ U}`, if one exists, and `0` otherwise. It is chosen by `Classical.choice`.
- `HeisenbergIwahoriSetting J₁ J H₁ L M U η θ`: `J₁ ≤ J`, `J` normalizes `J₁`, `η` is a Heisenberg
  pair over `θ`, `J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` is an Iwahori-type factorization, `θ` is trivial
  on `H₁ ∩ L` and on `H₁ ∩ U`, and every `g ∈ J` has a nonzero normalizing operator.
- `twistByCharacter κ χ`: the representation `g ↦ χ(g) κ(g)`.
- `IsUpperDoubling J₁ J H₁ U θ`: there is a set `Sg ⊆ J` that, together with `J₁ ∩ U`, generates
  a subgroup containing `J ∩ U`. Each `s ∈ Sg` comes with three subgroups `L'`, `M'`, `U'`. They
  give a second Iwahori-type factorization `J₁ = (J₁ ∩ L')(J₁ ∩ M')(J₁ ∩ U')`, `θ` is trivial on
  `H₁ ∩ L'` and `H₁ ∩ U'`, `U' ≤ U` and `s ∈ U'`. Finally
  `s = (ℓ₁ s ℓ₁⁻¹)(ℓ₂ s ℓ₂⁻¹) j` for some `ℓ₁, ℓ₂ ∈ J ∩ M'` and `j ∈ J₁`.

## Main result

`HeisenbergIwahoriSetting.exists_extension` assumes a Heisenberg–Iwahori setting on a
finite-dimensional complex vector space `W` (`FiniteDimensional ℂ W`) together with the following.

- A natural number `a` with `det η(j)^a = 1` for all `j ∈ J₁`.
- `P = (J ∩ U) ⊔ J₁` has finite index in `J`, prime to `dim W · a`.
- An element `w₀ ∈ J` with `w₀ U w₀⁻¹ ⊆ L` and `w₀⁻¹ L w₀ ⊆ U`.
- Either `IsUpperDoubling J₁ J H₁ U θ`, or `[P : J₁] = 2` and `[J : P]` is odd.

It concludes that there is a representation `κ` of `J` with `κ|_{J₁} = η`,
`η^{J₁ ∩ U} ≤ κ^{J ∩ U}` and `η^{J₁ ∩ L} ≤ κ^{J ∩ L}`.

## Auxiliary results

- `IsNormalizingOperator.exists_eq_smul` (Schur's lemma): two normalizing operators for the same
  `g` are proportional if the first is nonzero, `W` is finite-dimensional, `η` is irreducible and
  `g J₁ g⁻¹ ⊆ J₁`.
- `IsHeisenbergPair.exists_eq_smul_on_fixedSubspace`: let `W` be finite-dimensional, `η` a
  Heisenberg pair over `θ`, and `J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` an Iwahori-type factorization
  with `θ` trivial on `H₁ ∩ L` and `H₁ ∩ U`. An operator that preserves `η^{J₁ ∩ U}` and
  commutes there with `η(J₁ ∩ M)` acts on `η^{J₁ ∩ U}` by a scalar. This follows from
  `IsHeisenbergPair.eq_fixedSubspace_of_stable`: an eigenspace inside `η^{J₁ ∩ U}` that is stable
  under `J₁ ∩ M` is all of `η^{J₁ ∩ U}`.
- `mem_inf_sup_iff`: if `J` normalizes `J₁`, the elements of `(J ∩ U) ⊔ J₁` are the products
  `u j` with `u ∈ J ∩ U` and `j ∈ J₁`.
- `exists_extension_of_coprime_index`: the Library theorem `coprimeRepresentationExtension`,
  restated for subgroups `J₁ ≤ P ≤ J` of `G`: if `J` normalizes `J₁`, `η` is irreducible on a
  finite-dimensional space, every `g ∈ J` has a nonzero normalizing operator, `η` extends to `P`,
  `det η(j)^a = 1` for `j ∈ J₁`, and `[J : P]` is finite and prime to `dim W · a`, then `η`
  extends to `J`.
- `exists_comparison_character`: let `J₁ ≤ P ≤ J` with `J` normalizing `J₁` and `η`
  irreducible on a finite-dimensional space. If `κ` extends `η` to `J` and `κP` extends `η` to
  `P` by normalizing operators, then `κ(p) = φ(p) κP(p)` for a character `φ` of `P` trivial on
  `J₁`.
- `exists_character_extension_of_index_two`: if `J` normalizes `J₁`, `[P : J₁] = 2` and `[J : P]`
  is odd, then every character of `P` trivial on `J₁` extends to `J`.
- `fixedSubspace_lower_le`: let `J₁ ≤ J` with `J` normalizing `J₁`. If `κ` extends `η`,
  `κ(J ∩ U)` fixes `η^{J₁ ∩ U}`, and `w₀ ∈ J` satisfies `w₀ U w₀⁻¹ ⊆ L` and `w₀⁻¹ L w₀ ⊆ U`,
  then `κ(J ∩ L)` fixes `η^{J₁ ∩ L}`.

## Proof

Write `X = η^{J₁ ∩ U}`; it is nonzero (`IsHeisenbergPair.fixedSubspace_ne_bot`).

1. Normalized operators. Let `u ∈ J ∩ U` and let `T ≠ 0` be a normalizing operator for `u`.
   Since `J` normalizes `J₁`, both `u J₁ u⁻¹` and `u⁻¹ J₁ u` lie in `J₁`. The second inclusion
   and `u ∈ U` show that `T` preserves `X` (`IsNormalizingOperator.mem_fixedSubspace`). The first
   inclusion, `u ∈ U` and `m⁻¹ U m ⊆ U` for `m ∈ M` (part of `IsIwahoriFactorization`) show that
   `T` commutes on `X` with `η(J₁ ∩ M)` (`IsNormalizingOperator.commute_on_fixedSubspace`,
   applied to vectors `y ∈ X`, whose images `T y` lie in `X`). So `T` acts on `X` by a scalar
   `c`, and `c ≠ 0` because `T` is injective (its kernel is a subrepresentation of the
   irreducible `η`, since `u ∈ J` normalizes `J₁`). Thus `c⁻¹ T` is a
   normalizing operator that is the identity on `X` (`exists_normalized`). By Schur's lemma it is
   the only one (`normalized_unique`), so `normalizedOperator η U u` is this operator. Uniqueness
   gives `S_{uv} = S_u S_v`, `S_1 = 1` and `S_j = η(j)` for `j ∈ J₁ ∩ U`.
2. The extension `κP` to `P` (`exists_upperExtension`). Choose a factorization `p = u j` of each
   `p ∈ P` (`mem_inf_sup_iff`) and put `κP(p) = S_u η(j)`. This does not depend on the
   factorization: if `u j = u' j'`, then `u⁻¹ u' ∈ J₁ ∩ U` and `S_{u'} = S_u η(u⁻¹ u')`. It is
   multiplicative because `S_v η(j) = η(v j v⁻¹) S_v`. So `κP` is a representation of `P` that
   extends `η`, with `κP(u) = S_u` for `u ∈ J ∩ U`.
3. Some extension `κ₀` of `η` to `J`. The coprime extension theorem applies to `κP`
   (`exists_extension_of_coprime_index`). For `p ∈ P`, both `κ₀(p)` and `κP(p)` are normalizing
   operators for `p`. By Schur's lemma, `κ₀(p) = φ(p) κP(p)` for a character `φ` of `P` trivial on
   `J₁` (`exists_comparison_character`).
4. Extending `φ` to a character `Φ` of `J`.
   - Doubling case. Let `L'`, `M'`, `U'` be as in `IsUpperDoubling`, and let `x ∈ J ∩ U'`. As in
     step 1, since `x ∈ J` normalizes `J₁` we have `x J₁ x⁻¹ ⊆ J₁` and `x⁻¹ J₁ x ⊆ J₁`. With
     `x ∈ U'` the second inclusion shows that the operator `S_x` preserves `η^{J₁ ∩ U'}`. The first
     inclusion, `x ∈ U'` and `m⁻¹ U' m ⊆ U'` for `m ∈ M'` show that `S_x` commutes there with
     `η(J₁ ∩ M')`. So `S_x` acts there by a scalar. That space contains `X`, on which `S_x` is
     the identity, so the scalar is `1`
     (`normalizedOperator_apply_of_le`). Hence `κ₀(x)` acts on `η^{J₁ ∩ U'}` by `φ(x)`
     (`comparison_apply`). For `ℓ ∈ J ∩ M'` the operator `κ₀(ℓ)⁻¹` preserves `η^{J₁ ∩ U'}`. Hence
     `κ₀(ℓ x ℓ⁻¹) = κ₀(ℓ) κ₀(x) κ₀(ℓ)⁻¹` also acts there by `φ(x)`, so `φ(ℓ x ℓ⁻¹) = φ(x)`
     (`comparison_conj`). For `s = (ℓ₁ s ℓ₁⁻¹)(ℓ₂ s ℓ₂⁻¹) j` this gives `φ(s) = φ(s)²`, so
     `φ(s) = 1` (`comparison_eq_one_of_doubling`). The kernel of `φ` therefore contains `Sg` and
     `J₁`, hence `J ∩ U`, hence `P`, so `φ = 1` and `Φ = 1` works
     (`comparison_eq_one_of_isUpperDoubling`).
   - Index-two case. Since `[P : J₁] = 2` and `φ` is trivial on `J₁`, we have `φ² = 1`. Also
     `φ(g p g⁻¹) = φ(p)` whenever `g ∈ J` and `p, g p g⁻¹ ∈ P`: either both elements lie in `J₁`,
     or neither does, and then their quotient lies in `J₁` (`character_conj_eq_of_index_two`).
     The Library's transfer lemma `exists_character_extension_of_coprime_index`, applied with
     exponent `2` and odd index `[J : P]`, extends `φ` to `J`.
5. The twist `κ = Φ⁻¹ κ₀` (`twistByCharacter`) satisfies `κ(p) = κP(p)` for `p ∈ P`. In
   particular `κ` extends `η`, and `κ(u) = S_u` fixes `X` for `u ∈ J ∩ U`.
6. The lower part (`fixedSubspace_lower_le`). Let `y ∈ η^{J₁ ∩ L}` and `k ∈ J ∩ L`. The vector
   `z = κ(w₀)⁻¹ y` lies in `X`, because `J` normalizes `J₁`, so `w₀ (J₁ ∩ U) w₀⁻¹ ⊆ J₁ ∩ L`. Also `k' = w₀⁻¹ k w₀` lies in
   `J ∩ U`. So `κ(k) y = κ(w₀) κ(k') z = κ(w₀) z = y`.

## Relation to the literature

Bushnell–Kutzko (1993), (5.2.4), printed pp. 167–169, construct an extension `κ_M` of `η` to
`J(β, 𝔄)` when `𝔅` is maximal, which is the case where `𝔄 = 𝔄_M`. They start from the
representation `η̂_M` of `U¹(𝔅_m) J¹(β, 𝔄)` given by (5.1.14), printed p. 163, which is built from
a simple character of a minimal order `𝔄_m`. They extend `η` to some `λ` on `J(β, 𝔄)` using a
Sylow pro-`p` subgroup; the Library records this step as `coprimeRepresentationExtension`. They
then write `λ = η̂_M ⊗ φ` on `U¹(𝔅_m) J¹(β, 𝔄)` for a character `φ` of the upper unipotent
subgroup of `GL(t, k_E)`, and show that `φ` extends to `GL(t, k_E)`.

This module follows the same plan with two changes.

- The extension `κP` of step 2 replaces `η̂_M`. It is built from `η` itself, by normalizing the
  intertwining operators on the fixed vectors of `J₁ ∩ U`.
- The book obtains the invariance of `φ` from (5.1.19): `η̂_M` is intertwined by all of `B^×`.
  Here, invariance of `φ` under `J ∩ M'` comes from the fixed vectors of a second Iwahori-type
  factorization (step 4).

The book then kills `φ` by conjugating with diagonal matrices when `q_E ≥ 3`, and with
permutation matrices when `q_E = 2` and `t ≥ 3`. Here the doubling relations of
`IsUpperDoubling` do this. In the remaining case `q_E = 2`, `t = 2`, the book uses that the
upper unipotent subgroup of `GL(2, 𝔽₂) ≅ S₃` is a quotient of `S₃`. Here the index-two case of
step 4 treats it.
