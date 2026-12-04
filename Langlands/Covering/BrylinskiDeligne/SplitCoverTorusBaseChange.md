# Base change of the torus data of a split cover by `K₂`

The module `Langlands.Covering.BrylinskiDeligne.SplitCoverTorusBaseChange` transports the torus
data of a split cover by `K₂` along a field extension `K / k`, from a split pinning `p` of a group
`G` over `k` to a base change `pK : p.BaseChange K` of `p`. It constructs:

- the identifications of the cocharacter and character lattices of the two pinned tori, the
  resulting equivalence of root data and the identification of the coroot lattices;
- the base changes of a Weyl-invariant quadratic form `Q`, of a bisector `D` of `Q` and of a
  bisector datum `(D, η)`;
- the change of field from the cover of `T(k)` by `K₂(k)` to the cover of `T'(K)` by `K₂(K)`,
  where `T'` is the torus of the base-changed pinning. It is `K₂(k) → K₂(K)` on the kernels, lies
  over the scalar extension of rational points, and carries the coroot lifts
  `({η(α^∨), a}, α^∨(a))` to the coroot lifts of the base-changed bisector datum.

## Setting

Throughout, `k` and `K` are fields in one universe `u` with `Algebra k K`, `G` is an affine group
scheme over `Spec k`, `p : SplitPinning G` is a split pinning with torus `T = p.torus`, and
`pK : p.BaseChange K` is a base change of `p` in the sense of
`Langlands.GroupScheme.Reductive.SplitPinningBaseChange`. The base change consists of a split
pinning `pK.pinning` of `G_K`, with torus `T' = pK.pinning.torus`, together with:

- an isomorphism `pK.torusIso : T' ≅ T_K` onto the base change of `T`;
- a bijection `pK.indexEquiv` from the root indices of `pK.pinning` to those of `p`, with
  `pK.simple_iff` (simple roots correspond to simple roots);
- `pK.root_eq` and `pK.coroot_eq`: transported along `pK.torusIso`, the roots and coroots of
  `pK.pinning` are the base changes of the corresponding roots and coroots of `p`.

`pK.simpleEquiv` is the induced bijection of simple roots, and `pK.torusPointMap : T(k) →* T'(K)`
is the scalar extension of rational points followed by `pK.torusIso⁻¹`.

No further hypothesis occurs. The extension `K / k` need not be finite, algebraic or separable,
and the group and its root system are arbitrary. The inclusion `kˣ → Kˣ` is written
`j = Units.map (algebraMap k K).toMonoidHom`.

## Origin

The construction is the torus part of the change of field of a Brylinski–Deligne cover.

- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by `K₂`*, Publ. Math.
  IHÉS 94 (2001), registered as `brylinski-deligne-2001-central-extensions`. The central
  extensions of `G(k)` by `K₂(k)` classified there are those which are, "roughly speaking,
  functorial in `k`", and their functoriality in `G` and `k` is determined (Introduction, printed
  p. 6). For a global field `F`, §10.4 (printed p. 70) and §10.7 (printed pp. 71–72) map the
  extension over `F` to the local extensions over the completions `F_v` and assemble the adelic
  cover. §11 (printed pp. 72–78) describes the extension of the cocharacter lattice `Y` by `kˣ`
  through the sections `s[n]` of the cover over the rank-one tori `α^∨(G_m)`: (11.1.4) and
  (11.1.5) (printed p. 73) give their cocycle `{a, b}^{Q(α^∨)}`. Paragraph 11.12 (printed
  pp. 77–78) transports the classifying data `(Q, E, φ)` from one split maximal torus to another
  through the elements of `G(k)` conjugating the first torus to the second. The present module
  transports the data instead along the isomorphism `pK.torusIso` of tori and the lattice
  identifications it induces.
- W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), registered as `gan-gao-2018-langlands-weissman-program`. §2.4 (printed
  pp. 197–198) assumes `G` simply connected and rigidifies the extension by the sections
  `s_α : α^∨(G_m) → T_Q` over the rank-one tori `T_α = α^∨(G_m)`. §2.5 (printed
  pp. 198–199) treats a general split reductive group `G` through the coroot lattice
  `Y_sc = ℤ[Δ^∨] ⊂ Y` and the map `q : G_sc → G` from the simply connected cover of the derived
  group. §2.6 (printed pp. 200–202) introduces bisectors `D` of `Q` (`D(y, y) = Q(y)`) and the
  pairs `(D, η)` with `η : Y_sc → Fˣ` a homomorphism, and incarnates the cover of the torus as
  `T × K₂` with the cocycle given by `D` (printed p. 201). Proposition 2.5 (printed p. 201)
  computes, for a simple root `α`, the section `q ∘ s_α`, which is defined on the rank-one torus
  `α^∨(G_m)` of the simply connected cover: it sends the point `α^∨(a)` of that torus to
  `(α^∨(a), {η(α^∨), a})`, whose first coordinate is now a point of `T`. The proof writes it as a
  function of `a ∈ Fˣ`, `q ∘ s_α(a) = (α^∨(a), {η(α^∨), a})`. The Library and this module use
  this parametrized form: the coroot lift at `a` is `({η(α^∨), a}, α^∨(a))`, with the
  `K₂`-coordinate written first. The lift is parametrized by the unit `a`, and its value need
  not be determined by the point `α^∨(a)` of `T`.
- M. H. Weissman, *Covers of tori over local and global fields*, Amer. J. Math. 138 (2016),
  registered as `weissman-2016-covers-of-tori`. §4 (printed pp. 1557–1558) starts from a central
  extension `K₂ ↪ T' ↠ T` over a global field `F` and passes to the covers of the groups `T(F_v)`
  of the completions.

The invariants `Q` and `D` live on the cocharacter lattice `Y`, and `η` on the coroot lattice
`Y_sc`. These lattices do not change under base change of a split torus. Write
`e : Y → Y'` for the identification of cocharacter lattices (`cocharacterEquiv pK`),
`e_sc : Y_sc → Y'_sc` for its restriction to the coroot lattices (`corootLatticeEquiv pK`), and
`j : kˣ → Kˣ` for the inclusion. The cover over `K` attached to the base-changed pinning
therefore has invariants `Q ∘ e⁻¹`, `D ∘ (e⁻¹ × e⁻¹)` and `η_K = j ∘ η ∘ e_sc⁻¹`. With this
`η_K` the change of field respects the parametrized coroot lifts. Let `α'^∨ = e α^∨` be the
corresponding simple coroot of the base-changed pinning. The change of field acts on `K₂` by
`{c, a} ↦ {j c, j a}` and on points by `α^∨(a) ↦ α'^∨(j a)`. So it sends the lift at `a ∈ kˣ`,
`({η(α^∨), a}, α^∨(a))`, to `({j η(α^∨), j a}, α'^∨(j a)) = ({η_K(α'^∨), j a}, α'^∨(j a))`,
which is the lift for `η_K` at `j a ∈ Kˣ`. This is the statement `baseChangeTo_torusCorootLift`
below.

## Declarations: the lattice part

These declarations are in the namespace `Langlands.GroupScheme.SplitPinning.BaseChange`.

### The lattice identifications

- `cocharacterEquiv pK : cocharacterLattice p.torus ≃ₗ[ℤ] cocharacterLattice pK.pinning.torus`
  is base change of cocharacters `X_*(T) ≃ X_*(T_K)` (`cocharacterLattice.baseChangeEquiv` along
  `baseMap k K`), followed by the inverse of `cocharacterLattice.congr pK.torusIso`.
  `characterEquiv pK` on character lattices is built in the same way from
  `characterLattice.baseChangeEquiv` and `characterLattice.congr`.
- `cocharacterEquiv_apply`, `characterEquiv_apply`: the defining formulas.
  `congr_cocharacterEquiv`, `congr_characterEquiv`: transported along `pK.torusIso`, the
  identified (co)character is the base-changed (co)character.
- `cocharacterEquiv_coroot`:
  `cocharacterEquiv pK (p.rootDatum.coroot (pK.indexEquiv i)) = pK.pinning.rootDatum.coroot i`.
  `characterEquiv_root` is the same for roots, and `cocharacterEquiv_symm_coroot`,
  `characterEquiv_symm_root` are the inverse forms.
- `latticePairing_equiv`: the identifications preserve the pairing of characters with
  cocharacters, `⟨characterEquiv χ, cocharacterEquiv y⟩' = ⟨χ, y⟩`.
  `rootDatum_toLinearMap_equiv` is the same for the pairings of the two root data.
- `root'_cocharacterEquiv`, `coroot'_characterEquiv`: the corresponding statements for the root
  and coroot linear forms.
- `cocharacterEquiv_coreflection`: `cocharacterEquiv` intertwines the coreflection of `p` at
  `pK.indexEquiv i` with the coreflection of `pK.pinning` at `i`. `characterEquiv_reflection` is
  the same for reflections, and `cocharacterEquiv_symm_coreflection`,
  `characterEquiv_symm_reflection` are the forms for the inverse identifications.

### The equivalence of root data

- `rootDatumEquiv pK : RootPairing.Equiv p.rootDatum pK.pinning.rootDatum` is Mathlib's
  equivalence of root pairings. Its weight map is `characterEquiv pK`, its coweight map (which
  goes backwards, from the coweights of `pK.pinning` to those of `p`) is `(cocharacterEquiv pK)⁻¹`,
  and its bijection of indices is `pK.indexEquiv.symm`. The simp lemmas
  `rootDatumEquiv_weightMap`, `rootDatumEquiv_coweightMap` and `rootDatumEquiv_indexEquiv` record
  these. For comparison, `Langlands.GroupScheme.Reductive.PinningBaseChange` constructs
  `p.baseChangeRootDatumEquiv`, the equivalence of `p.rootDatum` with the root datum transported to
  the base-changed torus `T_K` itself, with the identity on root indices. `rootDatumEquiv pK`
  instead targets the root datum of the given pinning `pK.pinning`, whose torus is identified with
  `T_K` only through `pK.torusIso` and whose root indices are matched with those of `p` by
  `pK.indexEquiv`; it is built directly from `characterEquiv pK` and `cocharacterEquiv pK`.
- `mem_base_support_iff`: the equivalence respects the bases. A root index `i` of `p` is simple
  exactly when `pK.rootDatumEquiv.indexEquiv i` is simple for `pK.pinning`.

### The coroot lattices

- `map_corootLattice`: the image of the coroot lattice `CorootLattice p` (the `ℤ`-span of the
  coroots) under `cocharacterEquiv pK` is `CorootLattice pK.pinning`.
- `corootLatticeEquiv pK : CorootLattice p ≃ₗ[ℤ] CorootLattice pK.pinning` is the restriction of
  `cocharacterEquiv pK`. `corootLatticeInclusion_corootLatticeEquiv` states its compatibility with
  the inclusions of the coroot lattices into the cocharacter lattices.
- `corootLatticeEquiv_simpleCorootBasis`: it carries the simple coroot of `p` at
  `pK.simpleEquiv i` to the simple coroot of `pK.pinning` at `i`, for the bases
  `simpleCorootBasis`. The inverse form is `corootLatticeEquiv_symm_simpleCorootBasis`.
  `simpleCorootBasis_map` is the same statement for bases:
  `(simpleCorootBasis p).map (corootLatticeEquiv pK)` is
  `(simpleCorootBasis pK.pinning).reindex pK.simpleEquiv`.

### Rational points of the tori

- `torusPointMap_cocharacterPoint`: the scalar extension `pK.torusPointMap` sends the point
  `y(a)` (a cocharacter `y` evaluated at `a ∈ kˣ`) to `(cocharacterEquiv pK y)(j a)`.
- `pointMap_eq_torusPointMap`: `TorusSymbol.pointMap j (cocharacterEquiv pK) p.isSplitTorus`, the
  homomorphism `T(k) → T'(K)` that sends each generator `y(a)` to `(e y)(j a)`, is
  `pK.torusPointMap`. So the homomorphism described on generators is the geometric one.
- `torusPointMap_injective`: `pK.torusPointMap` is injective.

## Declarations: the cover part

These declarations are in the namespace `Langlands.Covering.BrylinskiDeligne`. Write
`e = cocharacterEquiv pK`.

### Quadratic forms, bisectors and bisector data

- `WeylInvariantQuadraticForm.baseChange pK Q` is the Weyl-invariant quadratic form `Q ∘ e⁻¹` on
  the cocharacter lattice of `T'`. Its form satisfies `baseChange_form_apply`, and
  `baseChange_form_cocharacterEquiv` gives `Q_K(e y) = Q(y)`.
  `polarization_baseChange_cocharacterEquiv` gives `B_{Q_K}(e y, e z) = B_Q(y, z)` for the
  polarizations.
- `Bisector.baseChange pK D` is the bisector `(y, z) ↦ D(e⁻¹ y, e⁻¹ z)` of `Q_K` for a bisector
  `D` of `Q`. The lemmas `Bisector.baseChange_form_apply` and
  `Bisector.baseChange_form_cocharacterEquiv` (`D_K(e y, e z) = D(y, z)`) describe it.
- `BisectorDatum.baseChange pK δ : BisectorDatum pK.pinning (Q.baseChange pK)` is the bisector
  datum with bisector `δ.bisector.baseChange pK` and
  `η_K = j ∘ δ.eta ∘ (corootLatticeEquiv pK)⁻¹`, read multiplicatively.
  - `baseChange_bisector` and `baseChange_eta_apply` are the defining formulas.
  - `baseChange_eta_corootLatticeEquiv`: `η_K` at `corootLatticeEquiv pK y` is `j (η y)`.
  - `baseChange_eta_simpleCorootBasis`: at the simple coroot of `pK.pinning` at `i`, `η_K` is `j`
    of `η` at the simple coroot of `p` at `pK.simpleEquiv i`.

### Change of field of the torus cover

In the namespace `TorusK2Cover`, for a bisector datum `δ` of `Q`:

- `baseChangeTo pK δ` is the homomorphism from `Extension p.isSplitTorus δ.bisector` to
  `Extension pK.pinning.isSplitTorus (δ.baseChange pK).bisector`. The source is the cover of
  `T(k)` by `K₂(k)` with cocycle `{a, b}^{D(y, z)}` on `(y(a), z(b))`, and the target is the cover
  of `T'(K)` by `K₂(K)` for the base-changed bisector. The map is `TorusSymbol.extensionMap` for
  `j`, `e`, the universal symbols of `k` and of `K`, and `θ = MilnorK2.map (algebraMap k K)`. In
  the coordinates `K₂ × T` of the covers it is `(α, x) ↦ (θ α, x_K)`.
- `baseChangeTo_inl`: on the kernels it is `MilnorK2.map (algebraMap k K) : K₂(k) → K₂(K)`.
  `baseChangeTo_left` states the same for the `K₂`-coordinate of an arbitrary element.
- `rightHom_baseChangeTo`: it lies over `pK.torusPointMap`, the scalar extension
  `T(k) → T'(K)` of rational points.
- `baseChangeTo_sectionMap`: it carries the distinguished section `x ↦ (1, x)` over `T(k)` to the
  distinguished section over `T'(K)`, at `pK.torusPointMap x`.

In the namespace `BisectorDatum`:

- `baseChangeTo_torusCorootLift`: for every simple index `i` of `pK.pinning` and every `a ∈ kˣ`,

  `TorusK2Cover.baseChangeTo pK δ (δ.torusCorootLift (pK.simpleEquiv i) a) =
  (δ.baseChange pK).torusCorootLift i (j a)`.

  The coroot lift of `p` at `a`, `({η(α^∨), a}, α^∨(a))` for the simple coroot `α^∨`
  corresponding to `i`, is carried to the coroot lift of the base-changed datum at `j a`,
  `({η_K(α'^∨), j a}, α'^∨(j a))`.

The module does not state that `baseChangeTo` is injective, because `MilnorK2.map` of a field
extension need not be injective.

## Proofs

- **Roots, coroots and pairings.** `cocharacterEquiv_coroot` and `characterEquiv_root` are
  `pK.coroot_eq` and `pK.root_eq` after cancelling `congr` against its inverse.
  `latticePairing_equiv` moves both sides along `pK.torusIso` with `latticePairing_congr` and then
  applies `latticePairing_baseChange` of `Langlands.GroupScheme.Torus.SplitLatticeBaseChange`.
  `rootDatum_toLinearMap_equiv` follows because the first component of `IsRootDatumOf` (for `p`
  and for `pK.pinning`) identifies the pairing of the root datum with `latticePairing`.
- **Reflections and coreflections.** `RootPairing.coreflection_apply` writes the coreflection as
  `y ↦ y − ⟨α, y⟩ α^∨`. The two ingredients, `α^∨` and `⟨α, y⟩`, are preserved by
  `cocharacterEquiv_coroot` and `root'_cocharacterEquiv`. The case of reflections is symmetric.
- **`rootDatumEquiv`.** The transpose condition of `RootPairing.Equiv` is the pairing
  compatibility, applied to `e⁻¹ y`. The root and coroot conditions are `characterEquiv_root` and
  `cocharacterEquiv_symm_coroot` read through `pK.indexEquiv.symm`. Bijectivity holds because both
  maps are linear equivalences. `mem_base_support_iff` is `pK.simple_iff`.
- **Coroot lattices.** `Submodule.map_span` reduces `map_corootLattice` to the equality of the
  image of the set of coroots of `p` with the set of coroots of `pK.pinning`, which is
  `cocharacterEquiv_coroot`. `corootLatticeEquiv` is `LinearEquiv.submoduleMap` followed by
  `LinearEquiv.ofEq`. Its value on a simple coroot is computed in the ambient cocharacter lattice
  with `corootLatticeInclusion_simpleCorootBasis` and `cocharacterEquiv_coroot`.
- **Points.** `pK.torusPointMap` is `rationalExtend k K` followed by the map of rational points
  along `pK.torusIso.inv`. `TorusSymbol.pointBaseChange_apply` identifies `rationalExtend` with
  `TorusSymbol.pointBaseChange` of `Langlands.Covering.BrylinskiDeligne.TorusCoverBaseChange`,
  which sends `y(a)` to `y_K(j a)` (`pointBaseChange_cocharacterPoint`). A local lemma states
  that the map of rational points along a homomorphism of tori `f` sends `y(a)` to `(y ≫ f)(a)`.
  Together they give `torusPointMap_cocharacterPoint`, since `y_K ≫ pK.torusIso.inv` is
  definitionally `cocharacterEquiv pK y`. `pointMap_eq_torusPointMap` compares two homomorphisms on
  the generators `y(a)` of `T(k)` (`TorusSymbol.closure_cocharacterPoint_eq_top`,
  `MonoidHom.eq_of_eqOn_dense`), using `TorusSymbol.pointMap_cocharacterPoint`.
  `torusPointMap_injective` is `TorusSymbol.pointMap_injective_of_linearEquiv` of
  `Langlands.Covering.BrylinskiDeligne.TorusK2AdelicCover`: `j` is injective because a
  homomorphism of fields is, and `e` is an isomorphism.
- **Forms.** The base-changed quadratic form is Weyl invariant by
  `isWeylInvariant_iff_coreflection`: invariance under the coreflections of `pK.pinning` reduces,
  through `cocharacterEquiv_symm_coreflection`, to invariance of `Q` under those of `p`. The
  diagonal condition of the base-changed bisector is that of `D` at `e⁻¹ y`.
- **The change of field.** `TorusSymbol.extensionMap` of
  `Langlands.Covering.BrylinskiDeligne.TorusCoverMaps` takes two hypotheses.
  `D_K(e y, e z) = D(y, z)` is `Bisector.baseChange_form_cocharacterEquiv`, and
  `{j a, j b}_K = θ {a, b}_k` holds by definition of `MilnorK2.map`. `baseChangeTo_inl`,
  `baseChangeTo_left` and `baseChangeTo_sectionMap` are `extensionMap_inclusion`,
  `extensionMap_left` and `extensionMap_sectionMap`. In `rightHom_baseChangeTo` and
  `baseChangeTo_sectionMap`, `pointMap_eq_torusPointMap` replaces the point map of
  `extensionMap` by `pK.torusPointMap`.
- **Coroot lifts.** Two elements of the cover are equal when their `K₂`-coordinates and their
  points agree. The `K₂`-coordinate of the image of `δ.torusCorootLift (pK.simpleEquiv i) a` is
  `θ {η(α^∨), a} = {j η(α^∨), j a}` (`MilnorK2.map_symbol`), and `j η(α^∨)` is `η_K(α'^∨)` by
  `baseChange_eta_simpleCorootBasis`. The point is `TorusSymbol.pointMap j e` at
  `α^∨(a)`, which is `(e α^∨)(j a) = α'^∨(j a)` by `TorusSymbol.pointMap_cocharacterPoint` and
  `cocharacterEquiv_coroot`.
