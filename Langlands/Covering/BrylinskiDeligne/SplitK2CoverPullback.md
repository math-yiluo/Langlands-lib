# Pull-back of a cover by \(K_2\) along a root-compatible homomorphism

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverPullback` proves
that the pull-back of a central extension of \(G(k)\) by \(K_2(k)\), in the
sense of `SteinbergTorusCover`, along a homomorphism \(\varphi : G' \to G\) of
split reductive groups that is compatible with the pinned root data is again
such a cover of \(G'(k)\), for the pulled-back bisector datum. From the
uniqueness proposition `SteinbergTorusCoverUniqueStatement` it then deduces
that every cover of \(G'(k)\) for that bisector datum is the pull-back. All
declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`.

The inputs that are hypotheses are the following.

- The pull-back `SteinbergTorusCover.pullback` takes, besides the cover and
  the root-compatible homomorphism, only the two compatibility conditions
  `hD` (on the bisectors) and `hη` (on \(\eta\) at the simple coroots); every
  other fact it uses is a theorem of the Library.
- `nonempty_pullbackEquiv` and `exists_pullbackHom` take the proposition
  `SteinbergTorusCoverUniqueStatement` as an explicit hypothesis. This module
  does not prove it.
- A root-compatible homomorphism is given as data, a term of the structure
  `RootCompatibleHom`. The only one constructed here is the identity of \(G\)
  (`RootCompatibleHom.id`); Levi subgroups, central isogenies and inclusions
  such as \(\mathrm{SL}_n \subset \mathrm{GL}_n\) are not constructed.

## Setting

The setting is that of `SteinbergTorusCover q M δ E` (module
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`), taken twice over the same
field \(k\), with no restriction on its size or characteristic.

- `p : SplitPinning G` is a split pinning of a connected reductive group \(G\)
  over \(\operatorname{Spec} k\), with pinned torus \(T\) and cocharacter
  lattice \(Y\); \(C \to D \to G\) is the simply connected cover of the derived
  group followed by its inclusion; `q : p.DerivedCoverPinning d π h` is a
  compatible based pinning of \(C\); `M` is a Chevalley model of `q.pinning`
  with full Steinberg group \(\mathrm{St}\)
  (`FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)`);
  `δ : BisectorDatum p Q` is a bisector datum \((D, \eta)\) of a Weyl-invariant
  quadratic form \(Q\) on \(Y\), with bisector cover \(E_D\) of \(T(k)\).
  The letter \(D\) names both the derived group (as in the Lean variables)
  and the bisector (as in Gan–Gao); the context separates the two.
- `p'`, \(C' \to D' \to G'\), `q'`, `M'`, \(\mathrm{St}'\), \(T'\), \(Y'\),
  `δ' : BisectorDatum p' Q'` \(= (D', \eta')\) and \(E_{D'}\) are the same data
  for a second group \(G'\).

A cover `S : SteinbergTorusCover q M δ E` is an extension of \(G(k)\) by
\(K_2(k)\) with central kernel, a map `S.steinbergHom` from \(\mathrm{St}\)
over \(\mathrm{St} \to C(k) \to G(k)\) and a map `S.torusHom` from \(E_D\) over
\(T(k) \to G(k)\) that is the inclusion on \(K_2(k)\), such that the torus word
\(h_\alpha(x)\) of a simple root goes to the lift
\((\{\eta(\alpha^\vee), x\}, \alpha^\vee(x))\) of \(E_D\), conjugation by the
image of \(e \in E_D\) acts on the image of \(\mathrm{St}\) through the image of
\(e\) in \(T(k)\), and the two images generate \(E\).

Below `derivedMap` and `torusMap` denote the maps \(C(k) \to G(k)\) and
\(T(k) \to G(k)\) for `p.derivedCoverChoice d π h`, and
`pinnedFullSteinbergProjection` the projection \(\mathrm{St} \to C(k)\).

## Points of \(G\)

- `derivedMap_pinnedFullSteinbergProjection_torusWord`: the image in \(G(k)\)
  of the torus word \(h_\alpha(x)\) of a simple root \(\alpha\) of \(C\) is
  \(\alpha^\vee(x) \in T(k)\), for the matched simple coroot \(\alpha^\vee\) of
  \(G\) (`q.simpleEquiv`). The proof compares the simple coroot of the pinning
  of \(C\) with that of \(G\) through the torus of \(C\)
  (`SplitCoverCorootComparison.scToTorus_scCoroot`, `scInclusion_scCoroot`)
  and uses `pinnedFullSteinbergProjection_torusWord`.
- `exists_projection_mul_torusMap`: every point of \(G(k)\) is the image of an
  element of \(\mathrm{St}\) times the image of a point of \(T(k)\). It combines
  `SplitReductiveCoverAssembly.exists_derived_mul_torus`
  (\(G(k) = C(k)\,T(k)\) up to the maps) with the surjectivity of
  \(\mathrm{St} \to C(k)\) (`pinnedFullSteinbergProjection_surjective`), which
  follows from the surjectivity half of the theorem
  `pinnedFullSteinbergPresentation` (the full torus-defect projection of the
  simply connected group \(C\) is bijective).

## Root-compatible homomorphisms

`RootCompatibleHom q' q M' M` is a structure with the following fields.

- `hom : G' ⟶ G`, a homomorphism \(\varphi\) of group schemes over
  \(\operatorname{Spec} k\).
- `cocharacterMap : Y' →ₗ[ℤ] Y`, a homomorphism \(e\) of the cocharacter
  lattices of the pinned tori, with `map_torusMap`:
  \(\varphi(t)\) is the image of \(e_*(t)\) in \(G(k)\) for every
  \(t \in T'(k)\), where \(e_* : T'(k) \to T(k)\) is
  `TorusSymbol.pointMap (MonoidHom.id kˣ) e`, the homomorphism with
  \(e_*(y(x)) = (e\,y)(x)\).
- `steinbergHom : St' →* St`, with `map_derivedMap`: the image under
  \(\varphi\) of the image of \(g' \in \mathrm{St}'\) in \(G'(k)\) is the
  image of `steinbergHom g'` in \(G(k)\).
- `simpleMap`, a map \(\alpha' \mapsto \sigma(\alpha')\) from the simple roots
  of \(C'\) to the simple roots of \(C\), with `steinbergHom_torusWord`:
  \(h_{\alpha'}(x) \mapsto h_{\sigma(\alpha')}(x)\), and
  `cocharacterMap_coroot`: \(e\) sends the matched simple coroot of \(G'\) to
  the matched simple coroot of \(G\).
- `steinbergHom_torusAction`: `steinbergHom` intertwines the action of
  \(t \in T'(k)\) on \(\mathrm{St}'\),
  \(x_{\alpha'}(c) \mapsto x_{\alpha'}(\alpha'(t)\,c)\)
  (`ambientFullSteinbergTorusAction q'`), with the action of \(e_*(t)\) on
  \(\mathrm{St}\).

`pointMap_id` proves that \(e_*\) is the identity when \(e\) is, and
`RootCompatibleHom.id q M` is the identity of \(G\) with \(e\), the map of
Steinberg groups and \(\sigma\) all identities. The module constructs no
other root-compatible homomorphism.

## Maps of bisector covers

Let \(e : Y' \to Y\) be a homomorphism with
`hD : ∀ y z, δ.bisector.form (e y) (e z) = δ'.bisector.form y z`, that is
\(D(e\,y, e\,z) = D'(y, z)\).

- `bisectorCoverMap e hD : E_{D'} →* E_D` is `TorusSymbol.extensionMap` for
  the identity of \(k^\times\), the lattice map \(e\) and the identity of
  \(K_2(k)\): it sends \((b, t)\) to \((b, e_*(t))\). It is a homomorphism
  because the symbol \(\{\,,\,\}^{D'}\) on \(T'(k)\) is the pull-back of
  \(\{\,,\,\}^{D}\) along \(e_*\) (`TorusSymbol.symbol_pointMap`).
- `bisectorCoverMap_inl`: it is the identity on \(K_2(k)\);
  `rightHom_bisectorCoverMap`: it lies over \(e_*\).
- `bisectorCoverMap_torusCorootLift`: if \(e(\alpha'^\vee) = \alpha^\vee\) and
  \(\eta'(\alpha'^\vee) = \eta(\alpha^\vee)\) for simple coroots
  \(\alpha'^\vee\) of \(G'\) and \(\alpha^\vee\) of \(G\), it sends the lift
  `δ'.torusCorootLift α' x` \(= (\{\eta'(\alpha'^\vee), x\}, \alpha'^\vee(x))\)
  to `δ.torusCorootLift α x` \(= (\{\eta(\alpha^\vee), x\}, \alpha^\vee(x))\).

## The pull-back

Let `S : SteinbergTorusCover q M δ E`, `Φ : RootCompatibleHom q' q M' M` with
lattice map \(e\), and assume

- `hD`: \(D(e\,y, e\,z) = D'(y, z)\) for all \(y, z \in Y'\) (so
  \(Q'(y) = Q(e\,y)\));
- `hη`: \(\eta'(\alpha'^\vee) = \eta(\sigma(\alpha')^\vee)\) for every simple
  root \(\alpha'\) of \(C'\), the coroots being the matched simple coroots of
  \(G'\) and \(G\) as elements of the coroot lattices.

`S.PullbackGroup Φ` is the group
`Pullback S.extension.rightHom (rationalPoints.map Φ.hom)` of pairs
\((x, g')\) with \(x \in E\), \(g' \in G'(k)\) and the same image in \(G(k)\)
(module `Langlands.GroupTheory.ExtensionPullback`).

- `S.pullbackSteinbergHom Φ` sends \(g' \in \mathrm{St}'\) to
  \((S(\Phi(g')), \bar g')\), where \(\bar g'\) is the image of \(g'\) in
  \(G'(k)\); `S.pullbackTorusHom Φ hD` sends \(e' \in E_{D'}\) to
  \((S(\text{bisectorCoverMap}(e')), \bar e')\), where \(\bar e'\) is the image
  of \(e'\) in \(G'(k)\). Both land in the pull-back by `map_derivedMap` and
  `map_torusMap`. `pullbackTorusHom_inl` proves that the second is the
  inclusion `(pullbackExtension S.extension _).inl` on \(K_2(k)\).
- `S.pullback Φ hD hη : SteinbergTorusCover q' M' δ' (S.PullbackGroup Φ)` has
  extension `pullbackExtension S.extension (rationalPoints.map Φ.hom)`, central
  by `pullbackExtension_central`, and the two maps above. The relations are
  checked coordinatewise:
  - on torus words, the first coordinate uses `steinbergHom_torusWord`,
    `S.steinbergHom_torusWord` and `bisectorCoverMap_torusCorootLift` (with
    `cocharacterMap_coroot` and `hη`); the second uses
    `derivedMap_pinnedFullSteinbergProjection_torusWord` for \(G'\);
  - for conjugation, the first coordinate uses `S.conj_steinbergHom` and
    `steinbergHom_torusAction`; the second is the fact that the action of
    \(t \in T'(k)\) on \(\mathrm{St}'\) lifts conjugation by \(t\) in
    \(G'(k)\), `FullKernelData.derivedMap_torusAction`, applied with the
    theorem `SplitPinning.derivedCoverRootEquivariance`;
  - for generation, `exists_projection_mul_torusMap` for \(G'\) writes the second
    coordinate of \(z\) as the image of \(g' \cdot e'\); then
    \(z\) differs from \((\text{steinberg part})(\text{torus part})\) by an
    element of the kernel, which is the image of some \(b \in K_2(k)\), and
    \(z\) is the image of \(g'\) times the image of \(e' \cdot b\).
- `pullback_steinbergHom_fst` and `pullback_torusHom_fst`: the first
  coordinates of the generators are `S.steinbergHom (Φ.steinbergHom g')` and
  `S.torusHom (bisectorCoverMap _ hD e')` (both by `rfl`).

The construction has no hypothesis beyond `hD` and `hη`: the facts about
\(G'\) it uses are proved in the Library.

## Comparison with a given cover of \(G'(k)\)

Let `S' : SteinbergTorusCover q' M' δ' E'` be any cover of \(G'(k)\) for
\(\delta'\), with \(E'\) in `Type w`, and let `huniq` be the proposition
`SteinbergTorusCoverUniqueStatement.{u, w, max u v}` (module
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverUniquenessStatement`), which
this module assumes and does not prove. The universe `max u v` is that of the
pull-back group when \(k\) is in `Type u` and \(E\) in `Type v`.

- `nonempty_pullbackEquiv`: there is an equivalence of extensions of
  \(G'(k)\) by \(K_2(k)\) from `S'.extension` to
  `pullbackExtension S.extension (rationalPoints.map Φ.hom)`. The isomorphism
  given by `huniq` for `S'` and `S.pullback Φ hD hη` matches the generators,
  so it commutes with the inclusions of \(K_2(k)\)
  (`SteinbergTorusCover.apply_inl_of_compat`) and with the projections to
  \(G'(k)\) (`SteinbergTorusCover.rightHom_apply_of_compat`).
- `exists_pullbackHom`: there is a homomorphism \(f : E' \to E\) with
  1. \(f\) lying over \(\varphi(k)\): the image of \(f(x)\) in \(G(k)\) is
     \(\varphi\) of the image of \(x\) in \(G'(k)\);
  2. \(f\) the identity on \(K_2(k)\);
  3. \(f(S'(g')) = S(\Phi(g'))\) for \(g' \in \mathrm{St}'\);
  4. \(f(S'(e')) = S(\text{bisectorCoverMap}(e'))\) for \(e' \in E_{D'}\).

  It is the isomorphism of the previous item followed by the first projection
  of the pull-back. By `SteinbergTorusCover.hom_ext`, conditions 3 and 4
  determine \(f\).

## Mathematical origin

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), registered as
`gan-gao-2018-langlands-weissman-program` (retained PDF SHA-256
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`).

- §2.4–§2.6, printed pp. 197–201 (PDF pp. 215–219), describe a Brylinski–Deligne cover of a
  split group by a bisector datum \((D, \eta)\) and, in Proposition 2.5, the
  image \((\{\eta(\alpha^\vee), x\}, \alpha^\vee(x))\) of the section over
  \(\alpha^\vee(x)\); `SteinbergTorusCover` encodes these relations.
- §5.5, printed p. 216 (PDF p. 234), "Functoriality for Levi subgroups": a
  Brylinski–Deligne cover of \(G\) restricts to one of a proper Levi subgroup
  \(M\), and if the bisector data of the cover of \(G\) are \((D, \eta, n)\),
  those of the restriction are \((D, \eta|_{Y_M^{sc}}, n)\), with \(\eta\)
  restricted to the sublattice \(Y_M^{sc}\) generated by the simple coroots of
  \(M\). The degree \(n\) concerns the push-out of \(K_2\) to the roots of unity
  of order \(n\) and plays no role for extensions by \(K_2(k)\). In the
  notation above, a standard Levi subgroup \(M\), one containing \(T\) whose
  simple roots for the pinning induced from that of \(G\) are among the simple
  roots of \(G\), corresponds to \(G' = M\), \(T' = T\), \(e = \mathrm{id}\),
  \(D' = D\) and \(\sigma\) the inclusion of the simple roots of \(M\) among
  those of \(G\); conditions `hD` and `hη` then say \(D' = D\) and
  \(\eta' = \eta\) on the simple coroots of \(M\), that is,
  \(\eta' = \eta|_{Y_M^{sc}}\). The qualification is needed: for the
  diagonal torus and upper-triangular pinning of \(\mathrm{GL}_3\), the Levi
  subgroup with its \(2 \times 2\) block on the coordinates \(1\) and \(3\)
  has simple coroot
  \(\alpha_{13}^\vee = \alpha_{12}^\vee + \alpha_{23}^\vee\), which is not a
  simple coroot of \(\mathrm{GL}_3\), so with \(e = \mathrm{id}\) no
  \(\sigma\) satisfies `cocharacterMap_coroot`. The module does not construct
  the root-compatible homomorphism attached to a Levi subgroup.

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
K₂*, Publ. Math. IHÉS 94 (2001), source ID
`brylinski-deligne-2001-central-extensions`, SHA-256
`24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`, classify
central extensions of \(G\) by \(K_2\) and say in the introduction, printed
p. 6 (PDF p. 2), that they determine their functoriality in \(G\) and \(k\).
On the same page a central extension of \(G\) by \(K_2\) is a central
extension of sheaves of groups on the big Zariski site of
\(\operatorname{Spec} k\), so its pull-back along a homomorphism
\(G' \to G\) is a pull-back of extensions of sheaves. This module works
instead with extensions of the groups of rational points given by the
generators and relations of `SteinbergTorusCover`, and it states no comparison
between `SteinbergTorusCover.pullback` and the functoriality of
Brylinski–Deligne for central extensions of \(G\) by the sheaf \(K_2\).

The structure `RootCompatibleHom` is not taken from these sources. It collects
what the generators and relations of `SteinbergTorusCover` need from a
homomorphism \(\varphi\): a lattice map \(e\) on the tori, a lift of
\(\varphi\) to the full Steinberg groups of the simply connected covers that
sends simple torus words to simple torus words, and compatibility with the
torus actions. Its conditions constrain the supplied data \(e\), the map of
Steinberg groups and \(\sigma\); they relate these data to \(\varphi\) only on
\(k\)-points, through `map_torusMap` (agreement of \(\varphi\) with \(e_*\) on
\(T'(k)\)) and `map_derivedMap` (agreement on the images of the Steinberg
groups). The field `cocharacterMap_coroot` requires the supplied \(e\) to send
each simple coroot of \(G'\) to a single simple coroot of \(G\). A diagonal
embedding equipped with its induced lattice map, which sends a simple coroot
to a sum of several simple coroots, is therefore not a datum of this form.

The structure does not determine \(e\) from \(\varphi\), and over a finite
field the same \(\varphi\) can carry a different lattice map that meets all
the conditions. For example, take the diagonal
\(\mathrm{SL}_2 \to \mathrm{SL}_2 \times \mathrm{SL}_2\) over
\(\mathbb{F}_2\), with \(e\) the inclusion of the coroot lattice into the first
summand and \(\sigma\) choosing the first simple root. The only unit of
\(\mathbb{F}_2\) is \(1\), so both split tori have only the identity as a
rational point and every torus word \(h_\alpha(1)\) of the full Steinberg
groups is trivial. Hence the torus defects vanish, the pinned full Steinberg
projections of these simply connected groups are bijective, and transporting
the diagonal along them gives the map of Steinberg groups. The module does not
formalize this example; it shows that `RootCompatibleHom` is a condition on
the supplied data and does not single out a class of homomorphisms of group
schemes.
