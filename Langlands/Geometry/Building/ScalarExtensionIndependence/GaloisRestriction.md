# Restriction of root function families along a tower of Galois extensions

For fields `k ⊆ K ⊆ L`, a commutative group scheme `T` and an affine group scheme `G` over
`k`, this module restricts a root function family of `T_L ⊆ G_L` to a root function family of
`T_K ⊆ G_K`, and shows that the restriction is semilinear for the Galois actions when `K/k` is
normal.

## Statements

- `towerFieldRestrict T G O`: the family `O` over `L`, transported along the tower comparisons
  `torusTowerIso k K L T` and `(towerBaseChangeIso k K L G).symm` to the iterated base change
  `(G_K)_L`, and then restricted from `L` to `K` by `RootFunctionFamily.fieldRestrict`.
- `towerFieldRestrict_apply`: its value at a character `a` of `T_K` and a rational point `g`
  of `G_K` is the value of `O` at the tower character
  `StarActionFiniteStage.towerCharacterOf … a` of `T_L` and at the extended point
  `fieldEmbeddingSectionHom k K L G g`.
- `algebraBaseMap_comp_galoisBaseMap_restrictNormal`: for `σ ∈ Aut_k(L)` and `K/k` normal, the
  base maps satisfy `Spec L → Spec K → Spec K` (by `σ|_K`) equals `Spec L → Spec L → Spec K`
  (by `σ`); this is `AlgEquiv.restrictNormal_commutes`.
- `towerCharacterOf_galoisRepresentation`: the tower comparison of characters intertwines the
  Galois representation of `σ|_K` on characters of `T_K` with that of `σ` on characters of
  `T_L`. It is `StarActionFiniteStage.towerCharacterOf_transport` for the commuting square of
  base maps above.
- `galoisAction_towerFieldRestrict`: **semilinearity**: for `K/k` normal and `σ ∈ Aut_k(L)`,

  `galoisAction k K T G (σ|_K) (towerFieldRestrict T G O) =
    towerFieldRestrict T G (galoisAction k L T G σ O)`.

- `galoisAction_towerFieldRestrict_of_fixed`: if `K/k` and `L/k` are normal and `O` is fixed by
  all of `Aut_k(L)`, then its restriction is fixed by all of `Aut_k(K)`.

## Proofs

Semilinearity is checked pointwise with `towerFieldRestrict_apply`. On characters it is
`towerCharacterOf_galoisRepresentation` for `σ⁻¹`; on rational points it is
`fieldEmbeddingSectionHom_conjugate`, which says that extending a point from `K` to `L`
intertwines the conjugations by `σ⁻¹|_K` and `σ⁻¹`. The last statement follows because every
`τ ∈ Aut_k(K)` is the restriction of some `σ ∈ Aut_k(L)` (`AlgEquiv.restrictNormalHom_surjective`).
