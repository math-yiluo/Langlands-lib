# Existence of the presented K₂ cover of split reductive points, and incarnation

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverExistence` proves that the
central extension of the rational points of a split reductive group by Milnor `K₂`, described by
generators and relations in the structure `SplitK2Cover.SteinbergTorusCover`, exists over every
field and is unique up to a compatible isomorphism. It fixes a chosen such cover. It also states,
without proving them, the essential surjectivity and the full faithfulness of the incarnation of
Brylinski–Deligne lattice data by bisector data. All declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne`.

## Setting

The setting is that of `SplitK2Cover.SteinbergTorusCover` (module
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`, whose Markdown page describes it in full):

- `k` is a field in the universe `u`, with no restriction on its size or characteristic;
- `G` is a group scheme over `Spec k` with `[IsAffineHom G.X.hom]` and a split pinning
  `p : SplitPinning G`, with pinned maximal torus `T` and cocharacter lattice `Y`;
- `C → D → G` is the simply connected cover of the derived group followed by its inclusion
  (`h : IsSimplyConnectedDerivedCover d π`, with `[IsAffineHom C.X.hom]`), and
  `q : p.DerivedCoverPinning d π h` is a compatible based pinning of `C`;
- `CD` are Chevalley Lie data of the root datum of `q.pinning` and
  `M : CD.toChevalleyData.ChevGroup k` is a Chevalley model;
- `Q : WeylInvariantQuadraticForm p` is a Weyl-invariant integral quadratic form on `Y`, and
  `δ : BisectorDatum p Q` is a bisector datum `(D, η)`: a bilinear form `D` on `Y` with
  `D(y, y) = Q(y)` and a homomorphism `η : Y_sc → kˣ` from the coroot lattice.

For a group `E`, `SteinbergTorusCover q M δ E` is a central extension of `G(k)` by `K₂(k)` on
`E` with a homomorphism from the full Steinberg group of `C(k)` and a homomorphism from the
bisector cover `E_D` of `T(k)` (the product on `K₂(k) × T(k)` twisted by the cocycle of `D`),
subject to the relations listed there: the torus word `h_α(a)` of a simple root goes to the lift
`({η(α^∨), a}, α^∨(a))` of `E_D` (Gan–Gao 2018, Proposition 2.5), conjugation by an element of
`E_D` acts on the image of the Steinberg group through the action of `T(k)`, and the two images
generate `E`.

None of the setting data is an extra assumption. The Library proves that they exist:

- `Langlands.GroupScheme.simplyConnectedDerivedCoverExistence`: every connected reductive group
  over a field has a derived subgroup `d : D ⟶ G` with a simply connected central cover
  `π : C ⟶ D`;
- `Langlands.GroupScheme.SplitPinning.nonempty_derivedCoverPinning`: such a cover has a pinning
  `q` compatible with `p`;
- `Langlands.GroupScheme.SplitExistence.nonempty_chevalleyLieData`: every reduced root datum with
  finitely many roots and finitely generated character lattice, here that of `q.pinning`, has
  Chevalley Lie data;
- `Langlands.GroupScheme.SplitExistence.ChevalleyData.nonempty_chevGroup`: Chevalley data have a
  Chevalley model over every field;
- `Langlands.Covering.BrylinskiDeligne.WeylInvariantQuadraticForm.nonempty_bisector`: every `Q`
  has a bisector `D`, and `(D, 1)`, with `η` the trivial homomorphism, is a bisector datum.

## Existence and uniqueness of the presented cover

The following are in the namespace `SplitK2Cover` and hold in the setting above with no further
hypothesis.

- `nonempty_steinbergTorusCover q M δ`: there are a group `E : Type u` and a
  `SteinbergTorusCover q M δ E`. The proof applies `SplitK2Cover.exists_steinbergTorusCover`,
  which builds the cover from four propositions taken as hypotheses, to the Library's proofs of
  them:
  - `pinnedFullSteinbergPresentation`: the quotient of the full Steinberg group of a split simply
    connected group by its torus defects maps bijectively onto the rational points;
  - `pinnedFullSteinbergUniversal`: under Steinberg's condition on the field, the projection of
    the full Steinberg group onto the rational points is a universal central extension;
  - `pinnedFullSteinbergKernelSymbol`: for every Weyl-invariant quadratic form `Q`, a
    homomorphism from the kernel of that projection to `K₂(k)` sends the torus defect
    `h_α(a) h_α(b) h_α(ab)⁻¹` of every root to `{a, b}^{Q(α^∨)}` (after Matsumoto);
  - `SplitPinning.derivedCoverRootEquivariance`: a homomorphism `𝔾ₐ → C` equivariant for the
    pinned torus of `C` and a root `α` remains, after composition with `C → D → G`, equivariant
    for the pinned torus `T` of `G` and the matched root of `G`.

  Inside `exists_steinbergTorusCover`, a field satisfying Steinberg's condition
  (`SplitK2Cover.SteinbergFieldCondition`) receives the cover `steinbergCover` built from the
  full Steinberg group and the bisector cover, and the other fields, which are finite, receive
  `finiteCover`, the group `G(k)` itself, since `K₂` of a finite field is trivial.
- `existsUnique_steinbergTorusCover q M δ`: the conjunction of the existence above with
  uniqueness: for covers `S : SteinbergTorusCover q M δ E` and
  `S' : SteinbergTorusCover q M δ E'` on groups `E : Type v` and `E' : Type w` in arbitrary
  universes, there is a group isomorphism `f : E ≃* E'` with
  `f (S.steinbergHom g) = S'.steinbergHom g` for every element `g` of the full Steinberg group
  and `f (S.torusHom e) = S'.torusHom e` for every `e` in `E_D`. The first component is
  `nonempty_steinbergTorusCover`, the second the Library theorem
  `SplitK2Cover.steinbergTorusCoverUnique`.
- `presentedCoverGroup q M δ : Type u`, its group structure `instGroupPresentedCoverGroup`, and
  `presentedCover q M δ : SteinbergTorusCover q M δ (presentedCoverGroup q M δ)`: the group, the
  group law and the cover chosen from `nonempty_steinbergTorusCover` with `Classical.choose` and
  `Classical.choice`. By the uniqueness, every cover in any universe is isomorphic to
  `presentedCover q M δ` compatibly with both homomorphisms.

The relations of `SteinbergTorusCover` follow Brylinski–Deligne (2001, §11) and Gan–Gao (2018,
§2.4–§2.6), as explained in the Markdown page of `SplitK2Cover`. The existence here is derived
from the presentation, the universality and the kernel symbol of the Steinberg group of the
simply connected cover; it does not use the classification of central extensions by `K₂` of
Brylinski and Deligne, and the module does not compare the presented cover with the extension
that they attach to a central extension of `G` by the sheaf `K₂`.

## Incarnation of lattice data

A lattice datum (`LatticeDatum p Q E`, module `Langlands.Covering.BrylinskiDeligne.LatticeDatum`)
is the Brylinski–Deligne datum `(Q, 𝓔, φ)` on the cocharacter lattice, for the fixed `Q`: an
extension `𝓔` of `Y` by `kˣ` on the group `E` whose commutator of `x` and `y` is
`(-1)^{B_Q(x̄, ȳ)}` for the images `x̄, ȳ` in `Y` (so that `kˣ` is central), and an equivalence of
extensions `φ` from the rigidified extension `E_{Q_sc}` of the coroot lattice to the pullback of
`𝓔` along `Y_sc → Y`. An isomorphism of lattice data (`LatticeDatum.Iso`) is an equivalence of
the extensions of `Y` by `kˣ` whose pullback to `Y_sc` carries one comparison to the other. These
are the objects with quadratic form `Q` of the category `BD_G` of Gan–Gao (2018, Theorem 2.4,
printed p. 199) and its morphisms, which exist only between triples with the same `Q`.

The incarnation `δ.incarnation` of a bisector datum `δ = (D, η)` (`BisectorDatum.incarnation`) is
the lattice datum on `Y × kˣ` with the product
`(y₁, a₁)(y₂, a₂) = (y₁ + y₂, a₁ a₂ (-1)^{D(y₁, y₂)})`, whose comparison sends the distinguished
lift of each simple coroot `α^∨` to `(α^∨, η(α^∨))`. A morphism `ξ : BisectorDatum.Hom δ₁ δ₂` is
a function `ξ : Y → kˣ` with `ξ(y₁ + y₂) ξ(y₁)⁻¹ ξ(y₂)⁻¹ = (-1)^{D₁(y₁, y₂) - D₂(y₁, y₂)}` and
`ξ(α^∨) = η₂(α^∨)/η₁(α^∨)` for every simple coroot, and `ξ.incarnation`
(`BisectorDatum.Hom.incarnation`) is the resulting isomorphism
`LatticeDatum.Iso δ₁.incarnation δ₂.incarnation`.

The module states two propositions about the incarnation:

- `IncarnationEssSurjStatement.{u, v}`: for every field `F : Type u`, group scheme `G` over
  `Spec F` with `[IsAffineHom G.X.hom]`, split pinning `p`, Weyl-invariant quadratic form `Q`,
  group `E : Type v` and lattice datum `𝔈 : LatticeDatum p Q E`, there is a bisector datum `δ`
  for `Q` with `Nonempty (LatticeDatum.Iso δ.incarnation 𝔈)`.
- `IncarnationFullyFaithfulStatement.{u}`: in the same setting, for bisector data `δ₁, δ₂` for
  the same `Q`, the map `ξ ↦ ξ.incarnation` from `BisectorDatum.Hom δ₁ δ₂` to
  `LatticeDatum.Iso δ₁.incarnation δ₂.incarnation` is bijective.

These are Prop-valued definitions. The module states them and proves neither.

They are the two properties of the incarnation that Gan and Gao state in §2.6 (printed
pp. 200–201). There, `Bis_{G,Q}` is the category of pairs `(D, η)` of a bisector of `Q` and a
homomorphism `η : Y_sc → F^×`, with morphisms the functions `ξ : Y → F^×` satisfying their
conditions (a) and (b) and composition the pointwise product. These are exactly the morphisms
`BisectorDatum.Hom` of the Library, composed by `BisectorDatum.Hom.comp`. The incarnation functor
`Inc_G : Bis_G → BD_G → CExt(G, K₂)` sends `(D, η)` to the triple `(Q, E, f)` with
`E = Y × F^×` as above and `f(s_{Q_sc}(α^∨)) = (α^∨, η(α^∨))`; this is `BisectorDatum.incarnation`.
Gan and Gao attribute essential surjectivity to Weissman (their reference [70], *Covering groups
and their integral models*, Trans. Amer. Math. Soc. 368 (2016)), and state that, with their
morphisms, which differ slightly from Weissman's, the functor is also fully faithful, hence an
equivalence of categories. The second functor `BD_G → CExt(G, K₂)` is a quasi-inverse of the
equivalence of their Theorem 2.4, so these are equally properties of the first functor
`Bis_G → BD_G`, which is the one the module considers. Since morphisms in both categories
preserve `Q`, the module states the two properties for one quadratic form `Q` at a time, that is
for `Bis_{G,Q}` and the lattice data with that `Q`; its lattice data may live on a group in any
universe `v`.

- `SplitK2Cover.exists_cover_of_latticeDatum hI 𝔈`, in the setting of the previous section with
  `hI : IncarnationEssSurjStatement.{u, v}` as the only extra hypothesis: for a lattice datum
  `𝔈 : LatticeDatum p Q E` on a group `E : Type v`, there is a bisector datum `δ` for `Q` with
  `Nonempty (LatticeDatum.Iso δ.incarnation 𝔈)` and a group `E' : Type u` with a
  `SteinbergTorusCover q M δ E'`. The proof applies `hI` to `k`, `G`, `p`, `Q`, `E` and `𝔈` to
  obtain `δ`, and `nonempty_steinbergTorusCover q M δ` for the cover.

## Sources

- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by K₂*, Publ. Math.
  IHÉS 94 (2001), §11 (`brylinski-deligne-2001-central-extensions`).
- W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), Theorem 2.4, printed p. 199, and §2.6 with Proposition 2.5, printed
  pp. 200–201 (PDF pp. 217–219 of the retained file, which is the whole volume)
  (`gan-gao-2018-langlands-weissman-program`, SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`).
