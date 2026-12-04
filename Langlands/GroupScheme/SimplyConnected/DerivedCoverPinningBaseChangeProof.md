# Existence of base changes of derived-cover pinnings

The module `Langlands.GroupScheme.SimplyConnected.DerivedCoverPinningBaseChangeProof` proves
`Langlands.GroupScheme.SplitPinning.DerivedCoverPinning.BaseChangeExistsStatement`, stated in
`Langlands.GroupScheme.SimplyConnected.DerivedCoverPinningBaseChange`: for all fields `k`, `K` in
universe `u` with `Algebra k K`, group schemes `G`, `D`, `C` over `Spec k` (with `G` and `C`
affine over the base), a split pinning `p` of `G`, a simply connected cover `π : C → D` of the
derived subgroup `d : D → G` (`h : IsSimplyConnectedDerivedCover d π`), every derived-cover
pinning `q` of `p` and every base change `p_K` of `p`, the type `q.BaseChange K p_K` is nonempty.
The theorem is `DerivedCoverPinning.baseChangeExists`, universe-polymorphic in `u`, with no
hypothesis beyond the statement. All declarations are in the namespace
`Langlands.GroupScheme.SplitPinning`.

## Notation

Write `b : Spec K → Spec k` for `baseMap k K`, `(-)_K` for base change along `b`, and
`d_K`, `π_K` for the base changes of `d` and `π`. The derived-cover pinning `q` has the torus
`T_sc = C ×_G T`, the scheme-theoretic preimage of the pinned torus `T` of `p` under `π ≫ d`; in
the Library this is `subgroupIntersection (π ≫ d) p.inclusion`, the torus `scTorus` of
`p.derivedCoverChoice d π h`, with the projections `scInclusion : T_sc → C` and
`scToTorus : T_sc → T`. Over `K` the corresponding preimage is the torus `scTorus` of
`p_K.pinning.derivedCoverChoice d_K π_K h_K`, with `h_K = h.fieldBaseChange K`
(`IsSimplyConnectedDerivedCover.fieldBaseChange`); it is the fibre product of `π_K ≫ d_K` with
the inclusion of the torus `T'` of the split pinning `p_K.pinning`.

## The comparison of preimage tori

- `DerivedCoverPinning.preimageTorusIso p_K`: an isomorphism of group schemes from
  `subgroupIntersection (π ≫ d)_K (p.inclusion)_K` to `subgroupIntersection (π_K ≫ d_K)
  p_K.pinning.inclusion`. It is `pullback.map` with the identities on `C_K` and `G_K` and the
  inverse of the torus isomorphism `p_K.torusIso : T' ≅ T_K` on the torus factor; its inverse is
  `pullback.map` with `p_K.torusIso.hom`. The squares commute because
  `(π ≫ d)_K = π_K ≫ d_K` (`Functor.map_comp`) and because the inclusion of `T'` is
  `p_K.torusIso.hom` followed by `(p.inclusion)_K` (`p_K.inclusion_eq`).
- `DerivedCoverPinning.scTorusBaseChangeIso p_K : (T_sc)_K ≅ T'_sc`, the composite of
  `subgroupIntersectionBaseChangeIso b (π ≫ d) p.inclusion` (base change preserves the fibre
  product, as the base-change functor preserves pullbacks; the same comparison underlies
  `commutativeSubgroupIntersectionBaseChangeIso`) with `preimageTorusIso`, viewed as an
  isomorphism of commutative group schemes by `CommGroupScheme.isoOfGroupIso`.
- `scTorusBaseChangeIso_hom_scInclusion`: followed by the inclusion `T'_sc → C_K` it is the base
  change of `scInclusion : T_sc → C`; this is `PreservesPullback.iso_hom_fst`.
- `scTorusBaseChangeIso_hom_scToTorus`: followed by `T'_sc → T'` it is the base change of
  `scToTorus : T_sc → T` followed by `p_K.torusIso.inv`; this is `PreservesPullback.iso_hom_snd`.

## The base change of `q`

Let `c_K : q.pinning.BaseChange K` be a base change of the split pinning of `C`, with its torus
isomorphism `c_K.torusIso` from the torus of `c_K.pinning` to `(T_q)_K`, where `T_q` is the torus
of `q.pinning`.

- `DerivedCoverPinning.coverTorusIso p_K q c_K` is the composite
  `c_K.torusIso ≪≫ (q.torusIso)_K ≪≫ scTorusBaseChangeIso p_K`, from the torus of `c_K.pinning`
  to `T'_sc`. By `coverTorusIso_hom_scToTorus`, followed by `T'_sc → T'` it equals
  `c_K.torusIso.hom ≫ (q.torusIso.hom ≫ scToTorus)_K ≫ p_K.torusIso.inv`.
- `DerivedCoverPinning.ofCoverBaseChange p_K q c_K : q.BaseChange K p_K` has `coverPinning := c_K`
  and `torusIso := coverTorusIso p_K q c_K`. Its three conditions:
  - `inclusion_eq`: by `scTorusBaseChangeIso_hom_scInclusion` and functoriality of base change,
    the composite with `T'_sc → C_K` is `c_K.torusIso.hom` followed by the base change of
    `q.torusIso.hom ≫ scInclusion`, which is `(q.pinning.inclusion)_K` by `q.inclusion_eq`; then
    `c_K.inclusion_eq` gives the inclusion of the torus of `c_K.pinning`.
  - `root_eq`: for a root index `i` of `c_K.pinning`, let `x = q.indexEquiv (c_K.indexEquiv i)`
    and `j = p_K.indexEquiv.symm x`. By `p_K.root_eq j` the root `j` of `p_K.pinning` is
    `p_K.torusIso.hom` followed by the base change of the root `x` of `p`
    (`characterLattice.congr_symm_apply`), and by `c_K.root_eq i` the root `i` of `c_K.pinning` is
    `c_K.torusIso.hom` followed by the base change of the root `c_K.indexEquiv i` of `q.pinning`.
    The latter is `(q.torusIso.hom ≫ scToTorus) ≫` (root `x` of `p`) by `q.root_eq`, and the base
    change of characters is compatible with this precomposition
    (`characterLattice.baseChange_precomp`). With `coverTorusIso_hom_scToTorus` the factor
    `p_K.torusIso.inv ≫ p_K.torusIso.hom` cancels.
  - `coroot_eq`: dually, `p_K.coroot_eq j` gives the coroot `j` of `p_K.pinning` as the base change
    of the coroot `x` of `p` followed by `p_K.torusIso.inv`; `q.coroot_eq` writes the coroot `x` as
    the coroot `c_K.indexEquiv i` of `q.pinning` followed by `q.torusIso.hom ≫ scToTorus`;
    `cocharacterLattice.baseChange_comp` moves the base change across the composition, and
    `c_K.coroot_eq i` identifies the base change of the coroot of `q.pinning` with the coroot `i`
    of `c_K.pinning` followed by `c_K.torusIso.hom`.
- `ofCoverBaseChange_coverPinning`: the split-pinning part of `ofCoverBaseChange p_K q c_K` is
  `c_K`, by definition.

## The theorem

`DerivedCoverPinning.baseChangeExists_of_splitPinning` derives the statement from
`SplitPinning.BaseChangeExistsStatement`: given the data, it takes a base change `c_K` of
`q.pinning` (a split pinning of `C`, which is affine) and returns
`ofCoverBaseChange p_K q c_K`. `DerivedCoverPinning.baseChangeExists` applies it to
`SplitPinning.baseChangeExists`, the proof of `SplitPinning.BaseChangeExistsStatement` in
`Langlands.GroupScheme.Reductive.SplitPinningBaseChangeProof` (which uses the scalar extension
`SplitPinning.baseChangeField` of a split pinning), so its type is exactly
`DerivedCoverPinning.BaseChangeExistsStatement.{u}` and it has no hypotheses. The proof uses only
the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

The pinned simply connected cover of the derived group, on the preimage of a split maximal
torus, is the one used by J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups
by `K₂`*, Publ. Math. IHÉS 94 (2001), §11 (printed pp. 72–78). Split reductive groups and their
pinnings are as in B. Conrad, *Reductive group schemes*, Autour des schémas en groupes I,
Panoramas et Synthèses 42–43 (2014), Definition 5.1.1 (p. 136) and Definition 6.1.1 (p. 186). The
argument here is the formal one that base change preserves fibre products and is functorial in
homomorphisms of tori, so the comparisons of roots and coroots for `q` carry over to `K`.
