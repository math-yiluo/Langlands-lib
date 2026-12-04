# Base change of a split pinning along a field extension

The module `Langlands.GroupScheme.Reductive.SplitPinningBaseChange` defines what it means for a
split pinning of the base change `G_K` of a group `G` over a field `k` to be the base change of a
given split pinning of `G`. It proves that scalar extension of rational points is compatible with
such a base change on the pinned torus, and it states that a base change exists along every field
extension `K / k`. The declarations are in the namespace `Langlands.GroupScheme`. Throughout, `k`
and `K` are fields in one universe `u` with `Algebra k K`, `G` is an affine group scheme over
`Spec k`, and `G_K` is `baseChanged k K G`, the pullback of `G` along
`baseMap k K : Spec K → Spec k`.

## Origin

The source is B. Conrad, *Reductive group schemes*, in *Autour des schémas en groupes* I,
Panoramas et Synthèses 42–43, Société Mathématique de France, 2014, registered as
`conrad-2014-reductive-group-schemes` (in the registered file the PDF page number equals the
printed page number).

- Definition 5.1.1 (printed p. 136): a reductive group `G` over a non-empty scheme `S` is *split*
  if it has a maximal torus `T` with an isomorphism `T ≃ D_S(M)` for a finite free `ℤ`-module `M`
  such that (1) the nontrivial weights of `T` on `𝔤` come from elements of `M`, (2) each root
  space `𝔤_a` is free of rank 1 over `O_S`, and (3) each coroot comes from an element of `M^∨`.
  The same page recalls that over a field the root spaces of a split pair `(G, T)` are
  one-dimensional.
- Definition 6.1.1 (printed p. 186): a *pinning* of a split reductive group `(G, T, M)` is a
  positive system of roots, equivalently a base `Δ`, together with trivializing sections
  `X_a ∈ 𝔤_a(S)` for the simple roots `a ∈ Δ`.
- Proposition 5.1.6 (printed p. 138): the root datum `(M, Φ, M^∨, Φ^∨)` of a split reductive
  group over a non-empty scheme is reduced. Conrad's Definition 1.3.3 (printed p. 27) of a root
  datum also admits non-reduced root data. For example, the roots `±e, ±2e` with coroots
  `±2e^∨, ±e^∨` on `ℤe` and its dual `ℤe^∨` form a root datum. Such a root datum is not the root
  datum of any split reductive group.
- Theorem 6.1.16 (printed p. 196) is stated for a non-empty scheme `S`. It contains the Isogeny
  Theorem and the Existence Theorem. The Existence Theorem says that every root datum is
  isomorphic to the root datum of a split reductive `S`-group. By Proposition 5.1.6 it concerns
  reduced root data, and its proof in §6.3 (printed p. 212) starts from a reduced root datum. So
  over a non-empty scheme `S`, every reduced root datum is isomorphic to the root datum of a
  split reductive `S`-group.
- Theorem 6.1.17 (printed p. 197), the Isomorphism Theorem, is also stated for a non-empty scheme
  `S`. The functor `(G, T, M, {X_a}) ↦ (R(G, T, M), Δ)` from pinned split reductive `S`-groups to
  based root data is fully faithful when isomorphisms are taken as morphisms. Its essential image
  consists of the reduced based root data, so it is an equivalence onto them.
- On p. 197 and at the opening of §6.3 (p. 212), the Existence Theorem over a general non-empty `S`
  is deduced from the one over `ℤ` by base change.

The conditions of Definition 5.1.1 and the data of Definition 6.1.1 are preserved under every
morphism `S' → S` between non-empty schemes, the only schemes those definitions concern. The
torus becomes `T_{S'} ≃ D_{S'}(M)`. The roots and coroots stay the same constant sections. The Lie
algebra and its root spaces for the split torus are formed compatibly with base change. Each
section `X_a` pulls back to a trivializing section of the corresponding base-changed root space.
So the base change of a pinned split reductive group is a pinned split reductive group with the
same based root datum. This module formalizes the case `S = Spec k`, `S' = Spec K`, where both
schemes are spectra of fields and hence non-empty. Because the torus of a split pinning of `G_K`
is its own scheme, the identification of its torus and of its root data with those obtained from
`G` is recorded as data.

The Library's `SplitPinning G` (module `Langlands.GroupScheme.Reductive.Pinning`) is the version
over a field `k`. It consists of the following data:

- a split maximal torus `inclusion : T → G`;
- a finite reduced root datum on the character and cocharacter lattices of `T` that is the root
  datum of `inclusion` (`IsRootDatumOf`);
- a base;
- `k`-linear trivializations of the weight spaces of the simple roots in the Lie algebra
  (`RootPinning`), whose values at `1` are the simple-root vectors `rootVector a`.

## Declarations

- `isAffineHom_baseChange_obj` is an instance saying that the base change of an affine group
  scheme along any morphism of base schemes is affine. The base change is the pullback along that
  morphism, and affine morphisms are stable under pullback.
- `SplitPinning.locallyOfFiniteType`: a group with a split pinning is locally of finite type over
  `k`. This follows from the smoothness contained in `IsConnectedReductive`. It supplies the
  finiteness hypothesis of `Lie.schemeScalarExtension`.
- `SplitPinning.baseChangeTorus K p` is the base change `T_K` of the pinned torus.
  `SplitPinning.baseChangeInclusion K p : T_K → G_K` is the base change of the inclusion
  `p.inclusion`.
- `SplitPinning.lieBaseChange K p X` is the image `1 ⊗ X` of a Lie algebra vector `X` of `G` in
  the Lie algebra of `G_K`. It uses the Library's `K`-linear identification
  `Lie.schemeScalarExtension : K ⊗_k Lie(G) ≃ Lie(G_K)`. The pulled-back vector can be written
  `1 ⊗ X` in `K ⊗_k Lie(G)`, as here, or `X ⊗ 1` in `Lie(G) ⊗_k K`. The two expressions differ
  only in the order of the tensor factors.
- `SplitPinning.BaseChange K p` is the type of base changes of `p` along `K / k`. A term of this
  type consists of:
  - a split pinning `pinning` of `G_K`;
  - an isomorphism `torusIso` from its torus to `T_K`, under which its inclusion is the base
    change of the inclusion of `p`
    (`inclusion_eq : groupHom torusIso.hom ≫ baseChangeInclusion K p = pinning.inclusion`);
  - a bijection `indexEquiv` from its root indices to those of `p`.

  These data satisfy four conditions:
  - simple roots correspond to simple roots (`simple_iff`);
  - each root, transported to `T_K` by `characterLattice.congr torusIso`, is the base change
    `characterLattice.baseChange` of the corresponding root of `p` (`root_eq`);
  - each coroot, transported by `cocharacterLattice.congr torusIso`, is the base change
    `cocharacterLattice.baseChange` of the corresponding coroot (`coroot_eq`);
  - each simple-root vector of `pinning` is `lieBaseChange K p X_a`, where `X_a` is the
    simple-root vector of `p` at the corresponding simple root (`rootVector_eq`).

  A base change is data, not a property: the bijection of indices and the isomorphism of tori are
  part of it.
- `SplitPinning.BaseChange.simpleEquiv` is the induced bijection of simple roots.
- `SplitPinning.BaseChange.torusPointMap q : T(k) → T'(K)` is a homomorphism into the rational
  points of the torus `T'` of `q.pinning`. It first applies `rationalExtend`, the scalar extension
  of `k`-points, which pulls a `k`-point back along `Spec K → Spec k`. It then applies
  `torusIso⁻¹`.
- `SplitPinning.BaseChange.rationalExtend_inclusion` is proved. Scalar extension of rational
  points `G(k) → G_K(K)` (`rationalExtend k K G`) carries the image of `t ∈ T(k)` under
  `p.inclusion` to the image of `torusPointMap q t` under `q.pinning.inclusion`. The proof rewrites
  with the naturality of `rationalExtend` (`rationalExtend_map`). It then uses `inclusion_eq` in
  the form `groupHom torusIso.inv ≫ pinning.inclusion = baseChangeInclusion K p`.

## Statement

`SplitPinning.BaseChangeExistsStatement.{u}` says the following. Take fields `k` and `K` in
universe `u` with `Algebra k K`, an affine group scheme `G` over `Spec k`, and a split pinning `p`
of `G`. Then the type `p.BaseChange K` is nonempty.

The statement covers every field extension, whether algebraic or transcendental, separable or
not, in every characteristic. It covers every split pinning, including one with an empty root
system. This module states it and does not prove it.

The mathematics is the stability of Conrad's Definitions 5.1.1 and 6.1.1 under base change,
recalled above. The following Library declarations bear on a proof:

- `connectedReductiveFieldExtensionStatement`: connected reductivity of `G_K`;
- `IsSplitTorus.baseChange`;
- `maximalTorusBaseChangeForward`: maximality of `T_K`;
- `characterLattice.baseChangeEquiv` and `cocharacterLattice.baseChangeEquiv`: the lattices of a
  split torus do not change under base change;
- `weightSpace_baseChange_mem`, together with `Lie.schemeScalarExtension`: weight vectors of `G`
  give weight vectors of `G_K` for the base-changed characters;
- `SplitPinning.baseChangeField` (module `Langlands.GroupScheme.Reductive.PinningFieldBaseChange`).
  This is a split pinning of the same pullback `G_K` along `algebraBaseMap k K` (the same morphism
  as `baseMap k K`). Its torus and inclusion are `T_K` and
  the base change of `p.inclusion`. Its root index type is `p.rootIndex`. Its root datum is that
  of `p` transported along the lattice base-change equivalences, and its base has the same support
  as `p.base`. Its simple-root vectors are `Lie.schemeScalarExtension G (1 ⊗ X_a)`
  (`baseChangeField_rootVector`).

This module does not import or use `SplitPinning.baseChangeField`.

## Use

Brylinski and Deligne, *Central extensions of reductive groups by `K₂`*, Publ. Math. IHÉS 94
(2001), §10.4 (printed p. 70) and §10.7 (printed pp. 71–72), registered as
`brylinski-deligne-2001-central-extensions`, start from a linear algebraic group `G` over a global
field `F` with a multiplicative `K₂`-torsor, such as a central extension of a reductive group by
`K₂`. They obtain local central extensions of the groups `G(F_v)` over the completions `F_v`, and
a central extension of the adelic group by the roots of unity of `F` that is split over `G(F)`. The
group `G(F_v)` is the group of `F_v`-points of the base change of `G` along `F → F_v`. A base
change of a split pinning along `F → F_v` relates pinned constructions over `F` to those over
`F_v`. These constructions include the torus, its rational points, the roots and the simple-root
vectors. `rationalExtend_inclusion` is the compatibility of this base change with the inclusion
`G(F) → G(F_v)` on the pinned torus.

The pullback instance is `ConnectedFibreLocus.isAffineHom_baseChange` with the group scheme as the first explicit argument of `isAffineHom_baseChange_obj`. [Fibre loci](ConnectedFibreLocusFibres.md)
