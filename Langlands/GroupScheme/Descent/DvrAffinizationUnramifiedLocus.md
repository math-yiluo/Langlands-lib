# Invariant quasi-affine opens from the unramified locus of the affinization

Module `Langlands.GroupScheme.Descent.DvrAffinizationUnramifiedLocus`. Let `R → R'` be a flat
algebra, with `R'` a discrete valuation ring. Let `G` be a group scheme over `Spec R'` and
`D : Datum (Spec.algebraMap R R') G` an actual Čech descent datum. An open `X'` of the
underlying scheme of `G` is *invariant* when `D.source ⁻¹ᵁ X' = D.target ⁻¹ᵁ X'`. This module
produces invariant quasi-affine opens inside an invariant open with affine generic fibre.

## Auxiliary statements

- `Langlands.AlgebraicGeometry.GenericFiniteness.locallyQuasiFinite_of_formallyUnramified`: a formally unramified morphism locally of finite
  type is locally quasi-finite. On affine charts this is Mathlib's instance making an
  essentially finite type, formally unramified algebra quasi-finite
  (`Mathlib.RingTheory.Unramified.LocalStructure`), via `HasRingHomProperty.iff_appLE`.
- `locallyOfFiniteType_toSpecΓ`: if `X ⟶ S` is locally of finite type and `S` is affine, the
  affinization map `X ⟶ Spec Γ(X, ⊤)` is locally of finite type. Its composite with
  `Spec Γ(X, ⊤) ⟶ Spec Γ(S, ⊤)` is, by `Scheme.toSpecΓ_naturality`.
- `le_unramifiedLocus_toSpecΓ`: if the affinization map restricts to an isomorphism over an open
  `D` of `Spec Γ(X, ⊤)`, the inverse image of `D` lies in the unramified locus of the
  affinization map.
- `Datum.source_restrict_pullback` and `Datum.target_restrict_pullback`: the restrictions of
  `D.source` and `D.target` to the inverse image of an open `X'` are base changes of
  `X' ⟶ Spec R'` along the two projections of the overlap. For the target, `X'` must be
  invariant. These paste `isPullback_morphismRestrict` (and the Library's
  `Datum.targetRestrictPullback`) with `Datum.source_pullback` and `Datum.target_pullback`.

## Invariance

`Datum.unramifiedLocus_image_invariant`: let `R → R'` be flat, `G` locally of finite type over
`R'`, and `X'` an invariant open whose underlying space is quasi-compact and quasi-separated.
Then the image in `G` of the unramified locus of the affinization map `X' ⟶ Spec Γ(X', ⊤)` is
invariant.

Proof. Write `X'_rel` for the common inverse image of `X'` in the relation scheme. The two
projections of the overlap are flat, being base changes of the flat map
`Spec R' ⟶ Spec R`. By the previous item and the Library's
`AffinizationFlatBaseChange.isPullback_toSpecΓ`, the affinization map of `X'_rel` is a base
change of the affinization map of `X'` in two ways: along the restricted source and along the
restricted target. By `UnramifiedLocus.unramifiedLocus_of_isPullback`, the unramified locus of
the affinization of `X'_rel` is therefore the inverse image of the unramified locus of `X'`
under both restrictions. The images in the relation scheme agree, which is the stated
invariance. This last step uses `IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback`,
as in the Library's `InvariantOpenQuotient.restrictOpen`.

## The one-step construction

`Datum.exists_invariant_quasiAffine_of_genericAffine`: let `R'` be a discrete valuation ring
and `G` smooth, separated, quasi-compact and locally of finite type over `R'`. Let `X'` be an
invariant open whose intersection with the generic fibre,
`X' ⊓ G.X.hom ⁻¹ᵁ SmoothDvrCodimensionOneOpen.genericOpen R'`, is affine. Then there is an open
`N ≤ X'` such that:

- `N` is quasi-affine and invariant;
- every point of `X'` in the generic fibre lies in `N`;
- if `X'` meets the special fibre, so does `N`.

Here `N` is the image in `G` of the unramified locus `N₀` of the affinization map
`u : X' ⟶ Spec Γ(X', ⊤)`. Write `Y` for `X'` as a scheme over `Spec R'` and `π` for a
uniformizer of `R'`.

- Invariance is the previous theorem.
- Quasi-affineness: `N₀ ⟶ Spec Γ(X', ⊤)` is formally unramified and locally of finite type,
  hence locally quasi-finite. It is separated because its composite with
  `Spec Γ(X', ⊤) ⟶ Spec Γ(Spec R', ⊤)` is. Zariski's main theorem in the Library's form
  `LocallyQuasiFiniteDescent.isQuasiAffine_of_locallyQuasiFinite` makes `N₀` quasi-affine, and
  so is its isomorphic image.
- Generic fibre: the generic part of `X'` is the basic open of the global function `π` (the
  Library's `SmoothDvrGlobalSections.mem_basicOpen_scalar_iff`). It is affine by hypothesis, so
  the Library's `isIso_toSpecΓ_restrict_basicOpen` makes `u` an isomorphism over the
  corresponding basic open of `Spec Γ(X', ⊤)`. That basic open therefore lies in `N₀`.
- Special fibre: `exists_smoothDvrFibreDenseAffineOpen` (Bosch–Lütkebohmert–Raynaud §6.4,
  Lemma 4) gives an affine open of `X'` that is dense in each fibre. The Library's
  `SmoothDvrPrincipalOpen.exists_affine_basicOpen_meeting_closedFibre` (BLR §6.5, Lemma 6)
  then gives a global function `f` whose basic open is affine and meets the special fibre.
  Over `D(f)` the map `u` is again an isomorphism, so this basic open lies in `N₀`.

Provenance: Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, proof of Theorem 1
in the general case, printed p. 162 (PDF p. 169), literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`, SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`. The source takes the open
`U'` of points where `u'` is quasi-finite and proves its stability by a dimension argument on
fibres. This module uses the unramified locus instead. That open is contained in the
quasi-finite locus, it still contains the opens supplied by Lemma 6, and its stability
needs only the base change of Kähler differentials (module
`Langlands.AlgebraicGeometry.UnramifiedLocus`). Quasi-affineness comes from Zariski's main
theorem, as in the source.
