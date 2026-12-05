# Root-compatible homomorphisms from homomorphisms of simply connected covers

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverDerivedCoverHom`
constructs root-compatible homomorphisms, in the sense of `RootCompatibleHom`
(module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverPullback`), from a
homomorphism of the simply connected covers of the derived groups that is
compatible with the pinned root points. The map of full Steinberg groups is
obtained from the universality of the Steinberg extensions, so
`SteinbergTorusCover.pullback` applies to such a homomorphism. All
declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`.

## Setting

The setting is that of `RootCompatibleHom q' q M' M`, over one field \(k\).

- `p : SplitPinning G` is a split pinning of a connected reductive group \(G\)
  over \(\operatorname{Spec} k\), with pinned torus \(T\) and cocharacter
  lattice \(Y\); \(C \to D \to G\) is the simply connected cover of the derived
  group followed by its inclusion; `q : p.DerivedCoverPinning d π h` is a
  compatible based pinning of \(C\); `M` is a Chevalley model of `q.pinning`
  with full Steinberg group \(\mathrm{St}\)
  (`FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)`).
- `p'`, \(C' \to D' \to G'\), `q'`, `M'`, \(\mathrm{St}'\), \(T'\) and \(Y'\)
  are the same data for a second group \(G'\).

In \(\mathrm{St}\), \(x_a(z)\) is the root generator of a root \(a\) of \(C\),
\(w_a(t) = x_a(t)\,x_{-a}(-t^{-1})\,x_a(t)\) the Weyl word and
\(h_a(t) = w_a(t)\,w_a(-1)\) the torus word. `pinnedSteinbergRoot q.pinning M a t`
is the signed root point \(x_a(t) \in C(k)\) given by the Chevalley model, and
`pinnedFullSteinbergProjection q.pinning M` is the projection
\(\mathrm{St} \to C(k)\), with \(x_a(z) \mapsto x_a(z)\). For \(t \in T'(k)\)
and a lattice map \(e : Y' \to Y\), \(e_*(t) \in T(k)\) is
`TorusSymbol.pointMap (MonoidHom.id kˣ) e`, with \(e_*(y(x)) = (e\,y)(x)\).
`ambientRoot q a` is the root of \(G\) matched with the root \(a\) of \(C\).

## Homomorphisms of the simply connected covers

`DerivedCoverHom q' q M' M` is a structure with the following fields.

- `hom : G' ⟶ G`, a homomorphism \(\varphi\) of group schemes, and
  `cocharacterMap : Y' →ₗ[ℤ] Y`, a lattice map \(e\), with `map_torusMap`:
  \(\varphi(t) = e_*(t)\) in \(G(k)\) for every \(t \in T'(k)\), as in
  `RootCompatibleHom`.
- `coverHom : C' ⟶ C`, a homomorphism \(\psi\) of group schemes, with
  `map_derivedMap`: \(\varphi\) of the image of \(c \in C'(k)\) in \(G'(k)\)
  is the image of \(\psi(c)\) in \(G(k)\).
- `rootMap`, a map \(a \mapsto \iota(a)\) from the roots of \(C'\) to the roots
  of \(C\), and `rootScale`, units \(c_a \in k^\times\), with
  - `corootHom_comp`: the coroot \(a^\vee : \mathbb{G}_m \to C'\) followed by
    \(\psi\) is the coroot \(\iota(a)^\vee\) of \(C\);
  - `map_root`: \(\psi(x_a(t)) = x_{\iota(a)}(c_a\,t)\) on signed root points;
  - `rootMap_neg`: \(\iota(-a) = -\iota(a)\); `rootScale_neg`:
    \(c_{-a} = c_a^{-1}\).
- `simpleMap`, a map \(\alpha' \mapsto \sigma(\alpha')\) from the simple roots
  of \(C'\) to the simple roots of \(C\), with `rootMap_simple`:
  \(\iota(\alpha') = \sigma(\alpha')\); `rootScale_simple`:
  \(c_{\alpha'} = 1\); and `cocharacterMap_coroot`: \(e\) sends the matched
  simple coroot of \(G'\) at \(\alpha'\) to the matched simple coroot of \(G\)
  at \(\sigma(\alpha')\).
- `charEval_ambientRoot`: for every root \(a\) of \(C'\) and \(t \in T'(k)\),
  the root of \(G\) matched with \(\iota(a)\), evaluated at \(e_*(t)\), equals
  the root of \(G'\) matched with \(a\), evaluated at \(t\).

`DerivedCoverHom.id q M` is the identity of \(G\) and of \(C\), with \(e\),
\(\iota\) and \(\sigma\) the identities and all \(c_a = 1\). The module
constructs no other `DerivedCoverHom`.

## The map of Steinberg groups

Let `Ψ : DerivedCoverHom q' q M' M`, and assume

- `hU'`: the projection \(\mathrm{St}' \to C'(k)\) is a universal central
  extension for extensions with middle group in the universe of \(k\);
- `hU`: the same for \(\mathrm{St} \to C(k)\).

The proposition `PinnedFullSteinbergUniversalStatement` (module
`Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergStatements`) states
this universality for split simply connected groups over an infinite field or
a finite field with more than four elements, not of nine elements when some
simple root is orthogonal to all other simple roots. This module does not use
it: `hU'` and `hU` are hypotheses.

- `isCentralExtension_pullbackSnd` (private): the second projection from the
  pull-back of \(\mathrm{St} \to C(k)\) along \(\psi(k)\) to \(C'(k)\) is a
  central extension (`pullbackExtension_central`).
- `steinbergHom hU' hU : St' →* St` is the universal lift of
  \(\mathrm{St}' \to C'(k)\) into this pull-back (`IsUniversalCentralExtension.lift`),
  followed by the first projection.
- `projection_steinbergHom`: the image of `steinbergHom g` in \(C(k)\) is
  \(\psi\) of the image of \(g\) in \(C'(k)\).
- `map_projection_torusWord`: \(\psi\) sends the image of \(h_a(x)\) in
  \(C'(k)\) to the image of \(h_{\iota(a)}(x)\) in \(C(k)\); both are coroot
  points (`pinnedFullSteinbergProjection_torusWord`), and `corootHom_comp`
  matches them.

Let moreover `v : kˣ` with `hv : (v : k) ^ 2 ≠ 1`.

- `steinbergHom_rootGenerator`: `steinbergHom` sends \(x_a(z)\) to
  \(x_{\iota(a)}(c_a\,z)\) for every root \(a\) of \(C'\). By
  `PinnedFullSteinbergFactorKernel.rootGenerator_eq_commutator`, in a full
  Steinberg group whose projection is universal,
  \(x_a(z) = [h_a(v), x_a((v^2-1)^{-1} z)]\). Under `steinbergHom` the entries
  of this commutator for \(x_a(z)\) have the same images in \(C(k)\) as the
  entries of the commutator for \(x_{\iota(a)}(c_a z)\), by
  `projection_steinbergHom`, `map_projection_torusWord` and `map_root`, and in
  a central extension a commutator depends only on the images of its entries
  (`IsCentralExtension.commutatorElement_eq_of_map_eq`).
- `steinbergHom_torusWord`: `steinbergHom` sends \(h_{\alpha'}(x)\) to
  \(h_{\sigma(\alpha')}(x)\) for simple \(\alpha'\). It sends the Weyl words of
  \(\alpha'\) to those of \(\sigma(\alpha')\), by the previous item with
  `rootMap_simple`, `rootScale_simple`, `rootMap_neg` and `rootScale_neg`.
- `steinbergHom_torusAction`: `steinbergHom` intertwines the action of
  \(t \in T'(k)\) on \(\mathrm{St}'\),
  \(x_a(z) \mapsto x_a(a(t)\,z)\) (`ambientFullSteinbergTorusAction q'`), with
  the action of \(e_*(t)\) on \(\mathrm{St}\). Both composites are
  homomorphisms from \(\mathrm{St}'\), so it suffices to compare them on root
  generators (`FullSteinbergGroup.hom_ext`), where it follows from
  `steinbergHom_rootGenerator` and `charEval_ambientRoot`.

## The root-compatible homomorphism

`Ψ.toRootCompatibleHom hU' hU v hv : RootCompatibleHom q' q M' M` has
\(\varphi\), \(e\) and \(\sigma\) from `Ψ` and the map of Steinberg groups
`steinbergHom hU' hU`; its field `map_derivedMap` comes from `Ψ.map_derivedMap`
and `projection_steinbergHom`, and the other fields are the theorems above.
`toRootCompatibleHom_hom` and `toRootCompatibleHom_steinbergHom` record the
first and the fourth (both by `rfl`).

## Mathematical origin

Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
`steinberg-2016-lectures-chevalley-groups` (PDF page = printed page plus 13).

- Chapter 7, (ix), printed p. 49 (PDF p. 62): a universal central extension
  \(E \to G\) completes every square over a homomorphism \(\rho : G \to G'\)
  and a central extension of \(G'\), by lifting into the fibre product
  \(\{(x, e') : \rho(x) = \pi'(e')\}\) and projecting. `steinbergHom` is this
  construction with \(\rho = \psi(k)\).
- Proof of Theorem 10, printed p. 50 (PDF p. 63), steps (2) and (3): in a
  central extension a commutator depends only on the classes of its entries,
  and \((h_\alpha(a), x_\alpha(t)) = x_\alpha(c\,t)\) with \(c = a^2 - 1 \ne 0\).
  `steinbergHom_rootGenerator` uses these two facts.

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), registered as
`gan-gao-2018-langlands-weissman-program`, §5.5, printed p. 216 (PDF p. 234),
"Functoriality for Levi subgroups", restrict a Brylinski–Deligne cover of
\(G\) to a proper Levi subgroup (written \(M\) there), with bisector datum
\((D, \eta|_{Y_M^{sc}})\): \(\eta\) is restricted to the lattice spanned by
the simple coroots of the Levi subgroup.

A standard Levi subgroup \(L \subset G\) containing \(T\), pinned compatibly
with \(G\), gives data of the shape of `DerivedCoverHom` with \(G' = L\),
\(\varphi\) the inclusion and \(e\) the identity of \(Y\). The roots and
simple roots of \(L\) are among those of \(G\), so \(\iota\) and \(\sigma\)
are the inclusions, and the inclusion of \(L\) lifts to a homomorphism
\(\psi\) from the simply connected cover of the derived group of \(L\) to
that of \(G\) carrying the root subgroup of each root of \(L\) to the root
subgroup of the same root of \(G\); these are standard facts about split
reductive groups, which this module neither states nor proves. On simple
roots the signed root points depend only on the pinnings
(`pinnedSteinbergRoot_simple`), which gives \(c = 1\) there; on the other
roots the units \(c_a\) allow the signed root points of the two
independently chosen Chevalley models to differ by units. This module does
not construct Levi subgroups, their pinnings or the homomorphism of their
simply connected covers: `DerivedCoverHom` takes \(\varphi\), \(\psi\) and
their compatibilities as data, and the only `DerivedCoverHom` it constructs
is `DerivedCoverHom.id`.

The structure `DerivedCoverHom` and the requirement `hv` are not taken from
these sources; they collect what the construction above uses. A unit \(v\)
with \(v^2 \ne 1\) exists exactly when \(k\) has more than three elements.
