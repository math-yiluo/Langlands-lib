# Galois stability of the Kostant slice of a Galois-compatible pinning: proof

This module proves `Langlands.GroupScheme.GaloisKostantSliceStatement` from
`Langlands.GroupScheme.Rational.GaloisKostantSlice`. The final theorem is
`Langlands.GroupScheme.galoisKostantSlice`. It uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

Setting: fields `k`, `K` with `k → K`, an affine group scheme `G` over `k`, and
`D : GaloisCompatiblePinningData k K G` (module
`Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning`). The data consist of a split
pinning `D.pinning` of `G_K`, a commutative group scheme `D.torus` over `k` with a morphism
`D.inclusion : D.torus → G`, an isomorphism `D.torusIso` from the pinned torus to the base
change `T_K` of `D.torus` with `D.inclusion_eq` (the pinned inclusion is `D.torusIso` followed by
the base change `j_K` of `D.inclusion`), a permutation action `D.action` of `Aut(K/k)` on the
simple roots, and `D.rootVectors_compatible` (the Galois map sends the pinned vector of a simple
root `a` to the pinned vector of `σ a`). For `σ ∈ Aut(K/k)` write `σ_*` for the Galois map
`Lie.baseChangeGaloisEquiv k K G σ` on `Lie(G_K)(K)`, and `e`, `h`, `f` for `principalPlus`,
`principalH` and `principalMinus` of `D.pinning`.

The proof follows the argument of the module `Langlands.Endoscopy.Weighted.KostantGalois`, which
treats pinnings given by `GaloisPinningData`. It shows that `σ_*` fixes `e`, `h` and `f`, and that
`σ_*` preserves the bracket. Since the slice is `f + z(e)`, it is then mapped into itself.

All declarations below are in the namespace `Langlands.GroupScheme.GaloisCompatiblePinningData`,
except the final theorem.

## Two finiteness facts obtained by descent

The bracket compatibility `Lie.baseChangeGaloisEquiv_lie` needs `G → Spec k` locally of finite
type, and the Galois map on the Lie algebra of the torus
(`Endoscopy.Weighted.KostantGalois.tangent`) needs `D.torus → Spec k` affine. The statement
assumes neither; both are descended from `K`.

- `baseChange_torus_isSplitTorus`: `T_K` is a split torus. It is isomorphic, through
  `D.torusIso`, to the pinned torus, which is split (`IsSplitTorus.of_iso`).
- `locallyOfFiniteType`: `G → Spec k` is locally of finite type. The base change `G_K` is smooth,
  because `D.pinning` is a pinning of a connected reductive group, hence locally of finite type.
  The morphism `Spec K → Spec k` is surjective, flat and quasi-compact (`fieldExtension_fpqc`),
  and local finite type descends along such morphisms (Mathlib,
  `Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent`), applied with
  `MorphismProperty.of_pullback_snd_of_descendsAlong`.
- `isAffineHom_torus`: `D.torus → Spec k` is affine. Its base change `T_K` is a split torus,
  hence affine (`IsSplitTorus.isAffineHom`), and affineness descends along the same morphism
  (`Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent.affine_descendsAlong_fpqc`).

## The raising vector

`baseChangeGaloisEquiv_principalPlus`: `σ_* e = e`. The map `σ_*` is additive, so it sends
`e = Σ_a X_a` to `Σ_a σ_* X_a`; by `D.rootVectors_compatible` this is `Σ_a X_{σ a}`, which is the
sum reindexed by the permutation `D.action σ` of the simple roots (`Fintype.sum_equiv`).

## The sum of the positive coroots

- A private lemma shows that `j_K` is a closed subgroup: by `D.inclusion_eq`, `j_K` is the
  inverse of `D.torusIso` followed by the pinned inclusion, which is closed because the pinned
  torus is a maximal torus (`IsClosedSubgroup.iso_comp`). A private local instance deduces that
  the underlying morphism of schemes of `j_K` is a monomorphism.
- `congr_coroot_rootIndexAction`: transported to the cocharacters of `T_K` by `D.torusIso`
  (`cocharacterLattice.congr`), the coroot of `D.rootIndexAction σ α` is the image of the coroot
  of `α` under the Galois action on cocharacters of `D.torus`
  (`cocharacterLattice.galoisRepresentation k K D.torus σ`). This is
  `IsRootDatumOf.galoisRootIndexEquiv_coroot` applied to the root datum transported to `T_K`
  (`D.transportedRootDatum_isRootDatum`); its hypothesis that the Weyl image of `j_K` is finite
  is `splitTorusWeylImageFinite` (`T_K` is split, `j_K` is closed and `G_K` is smooth). The
  coroots of the transported root datum are the transported coroots
  (`torusTransportRootDatum_coroot`).
- `galoisRepresentation_principalCocharacter`: the Galois action fixes the transport of
  `principalCocharacter D.pinning = Σ_{α of positive height} α^∨`. The Galois action and the
  transport are additive; the sum is reindexed by `D.rootIndexAction σ` (`Finset.sum_equiv`),
  which preserves heights (`D.height_rootIndexAction`, module
  `Langlands.GroupScheme.Rational.ChevalleyRootHeights`), and each term is matched by
  `congr_coroot_rootIndexAction`.

## The neutral vector

The lemmas of this section assume `D.torus → Spec k` affine, as an instance argument.

- `tangent_cocharacterTangent`: for a cocharacter `y` of `T_K`, the Galois map on the Lie algebra
  of `T_K` sends the tangent vector of `y` (`Lie.cocharacterTangent`) to the tangent vector of
  the Galois transport of `y`. Through the identification `toralTangent` of the Lie algebra of
  the split torus `T_K` with derivations on characters, two tangent vectors agree when they have
  the same value on every character (`toralAlgHom_ext`). On a character `σ ψ` the left side has
  value `σ(⟨ψ, y⟩) = ⟨ψ, y⟩` (`Endoscopy.Weighted.KostantGalois.tangent_character`, and integers
  are fixed by `σ`), and the right side has value `⟨σ ψ, σ y⟩ = ⟨ψ, y⟩`
  (`latticePairing_galoisRepresentation`, `Lie.characterValue_cocharacterTangent_snd`).
- `baseChangeGaloisEquiv_targetMap`: the differential of `j_K` (`Lie.targetMap`) intertwines
  the Galois maps on the Lie algebras of `T_K` and `G_K`. Both Galois maps are defined through
  the identification `Lie.kernelBaseChangeLinearEquiv` of the Lie algebra of a base change with
  coefficient change, which is natural in the group (`Lie.kernelBaseChangeLinearEquiv_target`);
  coefficient change commutes with the differential (`lieKernelMap_target`).
- `principalH_eq_targetMap`: `h` is the image under the differential of `j_K` of the tangent
  vector of the transported `principalCocharacter D.pinning`. This holds by unfolding
  `principalH` and `Lie.cocharacterLieVector` and rewriting with `D.inclusion_eq`.
- `baseChangeGaloisEquiv_principalH`: `σ_* h = h`, by combining the three preceding lemmas with
  `galoisRepresentation_principalCocharacter`.

## The lowering vector and the slice

- `baseChangeGaloisEquiv_principalMinus`: in good characteristic `σ_* f = f`. By
  `Ngo.principalTriple`, `(h, f')` satisfies `Ngo.IsPrincipalTriple` exactly when `f' = f`.
  The conditions of `Ngo.IsPrincipalTriple D.pinning h f'` are: `h` lies in the Lie algebras of
  the pinned torus and of the derived subgroup, `⁅h, e⁆ = 2e`, `⁅h, f'⁆ = -2f'`, `⁅e, f'⁆ = h`,
  and `f' = 0` when there are no roots. For `f' = σ_* f` the first three are those of `(h, f)`.
  The two bracket conditions follow by applying `σ_*` to those for `f`, using that `σ_*` is
  additive, preserves the bracket (`Lie.baseChangeGaloisEquiv_lie`, which uses
  `locallyOfFiniteType`) and fixes `e` and `h` (the latter uses `isAffineHom_torus`). The last
  condition holds because `f = 0` when there are no roots and `σ_* 0 = 0`. Hence `σ_* f = f`.
- `inKostantSlice_iff`: `Ngo.InKostantSlice D.pinning x` holds exactly when
  `⁅e, x - f⁆ = 0`. The definition of the slice applies the coefficient change along the
  identity `K → K` (which is the identity, `Lie.kernelCoefficientMap_id`) and takes the span of
  the result; what remains is membership in the kernel of `ad e`, which is
  `principalCentralizer`.
- `inKostantSlice_baseChangeGaloisEquiv`: if `⁅e, x - f⁆ = 0`, then applying `σ_*` gives
  `⁅σ_* e, σ_* x - σ_* f⁆ = 0`, which is `⁅e, σ_* x - f⁆ = 0`.

## The final theorem

`galoisKostantSlice : GaloisKostantSliceStatement` introduces the data of the statement and
applies `inKostantSlice_baseChangeGaloisEquiv`.

## Lean notes

- The module declares a local instance that the base change to `K` of an affine group scheme
  over `k` is affine (the base change of an affine morphism), needed to form `D.pinning`; the
  statement module declares the same instance.
- `torusGroupIso` is a private definition: the isomorphism of the underlying group schemes of the
  pinned torus and `T_K` given by `D.torusIso`.
- The options `synthInstance.maxHeartbeats 60000` and `maxRecDepth 12000` are set for the
  instance search of additive maps of the Lie algebra and for the unfolding of the Kostant slice.
