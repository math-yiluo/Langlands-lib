# Proof that every split pinning has a base change along every field extension

The module `Langlands.GroupScheme.Reductive.SplitPinningBaseChangeProof` proves
`Langlands.GroupScheme.SplitPinning.baseChangeExists`. Its type is exactly the
proposition `Langlands.GroupScheme.SplitPinning.BaseChangeExistsStatement.{u}`,
defined in `Langlands.GroupScheme.Reductive.SplitPinningBaseChange`.

For fields `k` and `K` in one universe `u` with `Algebra k K`, an affine group
scheme `G` over `Spec k` and a split pinning `p : SplitPinning G`, the statement
asks for an element of `p.BaseChange K`: a split pinning of
`G_K = baseChanged k K G` whose torus is identified with the base change `T_K` of
the pinned torus, compatibly with the base change of the inclusion, together with
a bijection of root indices under which simple roots correspond, roots and coroots
are the base changes of those of `p`, and the simple-root vectors are the images
`1 ⊗ X_a` (`SplitPinning.lieBaseChange`) of those of `p`. The proof adds no
hypothesis: the extension `K / k` may be transcendental or inseparable, of any
characteristic, and the root system may be empty.

## The construction

The proof uses the Library's scalar extension
`Langlands.GroupScheme.SplitPinning.baseChangeField` (module
`Langlands.GroupScheme.Reductive.PinningFieldBaseChange`), a split pinning of
`G_K` built from `p` for an arbitrary field extension. Its fields come from the
following Library results.

- Connected reductivity of `G_K`: `connectedReductiveFieldExtensionStatement`.
- Its torus is `T_K` and its inclusion the base change of `p.inclusion`
  (`baseChangeField_torus`, `baseChangeField_inclusion`). `T_K` is split by
  `IsSplitTorus.baseChange`. It is maximal by the forward direction of
  `maximalTorusBaseChange`, which is the same reduction chain as
  `maximalTorusBaseChangeForward`.
- Its root datum is `SplitPinning.baseChangeRootDatum`, that is
  `SplitRootDatum.baseChange`. This is the root datum of `p` carried along
  `characterLattice.baseChangeEquiv` and `cocharacterLattice.baseChangeEquiv`, with
  the same root indices. Its roots and coroots are by definition the
  `characterLattice.baseChange` and `cocharacterLattice.baseChange` of those of `p`
  (`SplitRootDatum.baseChange_root`, `SplitRootDatum.baseChange_coroot`).
- That this is the root datum of `T_K → G_K` is `IsRootDatumOf.baseChange`. Its
  three parts are proved as follows.
  - The pairing is unchanged: `latticePairing_baseChange`, since the integer
    exponent of an endomorphism of `𝔾ₘ` does not change under base change.
  - The roots of `T_K` on `Lie(G_K)` are the base changes of the roots of `T` on
    `Lie(G)`: `roots_baseChange`. This rests on the Lie scalar extension
    `Lie.schemeScalarExtension`, on `weightSpace_baseChange_mem` and on the
    weight decomposition for split tori.
  - Each reflection is realized by a normalizing point of `G_K`
    (`IsNormalizingPoint.exists_baseChange`) whose automorphism of `T_K` is the
    base change of the one for `p` (`characterAut_baseChange`).
- Reducedness: `SplitPinning.isReduced_baseChangeRootDatum`.
- The base is `SplitPinning.baseChangeBase`, the base of `p` carried along the
  same lattice equivalences. Its support is the support of the base of `p`
  (`SplitPinning.baseChangeBase_support`).
- The trivialization of the simple root space of `a` is
  `RootPinning.baseChangeTrivialization`, the map `c ↦ c • (1 ⊗ X_a)`. It is a
  `K`-linear isomorphism onto the weight space because that weight space is the
  `K`-span of `1 ⊗ X_a` (`RootPinning.weightSpace_baseChange_eq_span`). Its value
  at `1` is `Lie.schemeScalarExtension G (1 ⊗ X_a)`
  (`SplitPinning.baseChangeField_rootVector`).

## The proof

The definition `SplitPinning.fieldBaseChange K p : p.BaseChange K` takes
`pinning := p.baseChangeField`, `torusIso := Iso.refl _` and
`indexEquiv := Equiv.refl _`. The remaining fields are checked as follows.

- `inclusion_eq`: the inclusion of `baseChangeField` is by definition the base
  change of `p.inclusion`, so the condition is `𝟙 ≫ f = f`.
- `simple_iff`: the base of `baseChangeField` is `baseChangeBase`, whose support
  is the support of `p.base` (`baseChangeBase_support`).
- `root_eq` and `coroot_eq`: `characterLattice.congr` and
  `cocharacterLattice.congr` along the identity isomorphism are precomposition
  with `𝟙` and postcomposition with `𝟙`. The roots and coroots of
  `baseChangeRootDatum` are by definition the base changes of those of `p`.
- `rootVector_eq`: every simple root of `baseChangeField` is
  `baseChangeSimpleEquiv b` for a simple root `b` of `p`, and
  `baseChangeField_rootVector` identifies its root vector with
  `Lie.schemeScalarExtension G (1 ⊗ X_b)`. This is `p.lieBaseChange K X_b` by
  definition.

The lemmas `fieldBaseChange_pinning`, `fieldBaseChange_torusIso` and
`fieldBaseChange_indexEquiv` record these three choices. The theorem
`SplitPinning.baseChangeExists` applies `fieldBaseChange` to the given fields,
group and pinning. The axioms used are `propext`, `Classical.choice` and
`Quot.sound`.

## Mathematical origin

B. Conrad, *Reductive group schemes*, in *Autour des schémas en groupes I*,
Panoramas et Synthèses 42–43, Société Mathématique de France, 2014
(registered as `conrad-2014-reductive-group-schemes`), defines over a non-empty
base scheme `S`:

- split reductive groups `(G, T, M)` with `T ≃ D_S(M)`, roots and coroots coming
  from `M` and `M^∨`, and root spaces free of rank one (Definition 5.1.1,
  printed p. 136);
- pinnings, a base `Δ` with trivializing sections `X_a` of the simple root spaces
  (Definition 6.1.1, printed p. 186).

The statement proved here is the case `S = Spec k`, `S' = Spec K` of the
observation that these data pull back along a morphism `S' → S`. The pullback has
the same lattice, roots, coroots and base, and the sections `X_a` pulled back
remain trivializing. Conrad's Existence, Isogeny and Isomorphism Theorems
(Theorems 6.1.16 and 6.1.17, printed pp. 196–197) classify pinned split reductive
groups over any non-empty base by their based root data. The base change
constructed here has the same based root datum as `p`.
