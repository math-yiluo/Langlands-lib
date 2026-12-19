# Simply connected central covers of pinned affine models

This module proves the split case of the existence of a simply connected central cover of a
semisimple reductive group scheme (Brian Conrad, *Reductive group schemes*, in *Autour des
schémas en groupes*, Panoramas et Synthèses 42–43 (2014), Exercise 6.5.2(i)), for groups
presented by an `AffinePinnedModel`: a reductive group over an affine base `Spec R` with a
fibrewise maximal split coordinate torus, a constant reduced root datum on the coordinate
lattices, and trivialized root lines.

## Main result

`AffinePinnedModel.exists_simplyConnectedCentralCover (M : AffinePinnedModel)
(hss : ∀ s, IsSemisimple (geometricFiber M.group s))` gives a group scheme `C` over `M.base`
and a morphism `π : C ⟶ M.group` such that `C` is reductive, every geometric fibre of `C` is
simply connected (`IsFibrewiseSimplyConnected C`), and `π` is a central isogeny
(`IsCentralIsogeny π`: its kernel is finite over the base and central).

## Auxiliary results

- `PinnedSimplyConnectedCover.finite_quotient_corootSpan_of_equiv`: finiteness of the
  quotient of the coweight lattice by the integral coroot span is invariant under an
  equivalence of root data (`RootPairing.Equiv`).
- `PinnedSimplyConnectedCover.isCentral_of_weightMap_eq`: for reduced root data whose target
  weight lattice is torsion free, two root-datum isogenies `f, g : P ⟶ Q` with the same weight
  map have the same root factors, so `f` is central when `g` is. The proof compares
  `f.weightMap (root α) = n • root β` with `g.weightMap (root α) = root γ`; the two roots
  `β, γ` are then linearly dependent, so `β = ±γ` by reducedness, and torsion-freeness forces
  `n = 1` (the sign `-` is impossible since `n > 0`).
- `PinnedSimplyConnectedCover.isCentral_of_isCentral_ofFieldRealization`: a root-datum
  isogeny between the field realizations (`CoordinateRootDatum.fieldRealization`) of two
  coordinate root data is central when its transport `ofFieldRealization` to the coordinate
  root data is; the transport does not change root factors.
- `PinnedSimplyConnectedCover.isCentralIsogeny_baseChange_of_field`: let `φ : G ⟶ H` be a
  locally quasi-finite surjective homomorphism of reductive groups over `Spec R`, each with a
  fibrewise maximal split coordinate torus and constant root data `P`, `Q`, such that `φ`
  carries the torus of `G` into that of `H` by a torus map `τ` whose action on characters is
  the weight map of a central root-datum isogeny `g : Q ⟶ P`. Then for every field `k` with
  an `R`-algebra structure, the base change of `φ` to `Spec k` is a central isogeny. Over `k`
  the base change is flat (`flat_of_surjective`) and hence an isogeny
  (`isogeny_of_quasiFinite_flat_surjective_over_field`); `isogenyRootDatum` attaches to it a
  root-datum isogeny of the field realizations whose weight map is the action of `τ` on
  characters, and says that the isogeny of groups is central exactly when this root-datum
  isogeny is. Its transport to the coordinate root data has the weight map of `g`
  (`ofFieldRealization_weightMap`, `baseChangeTorusHom_exponentCharacter`), so it is central
  by `isCentral_of_weightMap_eq`.
- `PinnedSimplyConnectedCover.isFibrewiseMaximalTorus_of_field`: a coordinate split torus
  `i` of a group over `Spec R` whose base change to every field `k` over `R`
  (`splitTorus.baseChangeHom`) is a maximal torus is a fibrewise maximal torus; the residue
  field at each point is such a field.
- `AffinePinnedModel.finite_corootSpan_quotient_of_isSemisimple`: if one geometric fibre of
  a pinned affine model is semisimple, the coroots of the model's coordinate root datum span
  a sublattice of finite index in the coordinate cocharacter lattice. The geometric fibre is
  the base change to the algebraic closure `K` of a residue field, where the model gives a
  split maximal torus with root datum the field realization of the coordinate datum; the
  split semisimplicity criterion `splitSemisimpleRootDatum` gives finiteness for the field
  realization, and `finite_quotient_corootSpan_of_equiv` carries it back along
  `CoordinateRootDatum.fieldRealizationEquiv`.

## Proof of the main result

If the base is empty, the identity of `M.group` is the required cover (every fibre condition
is vacuous). Otherwise pick a point `s`; by
`finite_corootSpan_quotient_of_isSemisimple`, the coroots of the model's root datum `R(M)`
span a finite-index sublattice of the coweight lattice. This is the standard construction of
the simply connected cover through root data:

1. *The simply connected root datum.* `SimplyConnectedRootDatum.rootDatum` of `R(M)` has
   coweight lattice the integral coroot span of `R(M)` and weight lattice its dual. Its
   coroots span its whole coweight lattice (`SimplyConnectedRootDatum.corootSpan_rootDatum`),
   and `SimplyConnectedRootDatum.toRootDatum` is a root-datum morphism from `R(M)` to it whose
   weight map is injective (using finiteness of the quotient) and whose coweight map is
   injective.
2. *An integral Chevalley group.* The Existence Theorem over `ℤ`
   (`chevalleyIntegralExistence`; Conrad, Theorem 6.1.16(2), p.196) gives a reductive group `G₀` over
   `Spec ℤ` (in the form `ULift ℤ`) with a closed split coordinate torus `i₀` whose root datum
   `Q` on every field fibre is equivalent (by `e`) to the simply connected root datum. The
   torus is fibrewise maximal by `isFibrewiseMaximalTorus_of_field`, its root lines are free
   of rank one over the principal ideal domain `ℤ`
   (`pidRootWeightSpace_nonempty_linearEquiv`), and with the base of `Q` given by
   `RootDatumBase.base` this makes `G₀` a pinned affine model `N₀` over `ℤ`. Since the coroots
   of `Q` span its coweight lattice (`SimplyConnectedRootDatum.corootSpan_eq_top_of_equiv`),
   the scalar extension `N = N₀.scalarExtension M.ring` is fibrewise simply connected
   (`AffinePinnedModel.isFibrewiseSimplyConnected_of_corootSpan_eq_top`).
3. *The isogeny.* The composite `F = e ∘ toRootDatum : R(M) ⟶ Q` has injective weight and
   coweight maps, so `RootDatumIsogeny.ofHom` makes it a root-datum isogeny with all root
   factors `1`, which is central (`RootDatumIsogeny.ofHom_isCentral`). The affine split
   Isogeny Theorem (`affineSplitIsogenyTheorem`; Conrad, Theorem 6.1.16(1), p.196) realizes
   it by an isogeny `π : N.group ⟶ M.group` (in particular finite and surjective) carrying the torus of `N` into
   that of `M` by a torus map whose action on characters is the weight map of the root-datum
   isogeny.
4. *Centrality.* By `reductiveFibrewiseCentralIsogeny`, a surjective homomorphism of reductive
   groups is a central isogeny once its fibre over each residue field is one; this is
   `isCentralIsogeny_baseChange_of_field` applied to the residue field at each point.

The cover is `N.group`, the scalar extension of the integral Chevalley group of the simply
connected root datum of the model.
