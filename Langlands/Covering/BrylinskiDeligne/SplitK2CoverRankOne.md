# Covers by K₂ of simply connected groups of rank one, and of SL₂

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverRankOne` proves
that a simply connected semisimple group is its own simply connected derived
cover. It also states three propositions, which it does not prove:

- for a simply connected group of rank one, the homomorphism of the
  \(\mathrm{SL}_2\) of a root is an isomorphism onto the group of rational
  points;
- for \(G = \mathrm{SL}_2\), every central extension of \(G(k)\) by \(K_2(k)\)
  of the form `SteinbergTorusCover` is isomorphic to Kubota's cover of
  \(\mathrm{SL}_2(k)\) for the symbol \(\{a, b\}^{-Q(\alpha^\vee)}\);
- its push-out along a Steinberg symbol \(s\) is isomorphic to Kubota's cover
  for \(s(a, b)^{-Q(\alpha^\vee)}\).

## Setting

The notation is that of the modules
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestriction` and
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionPushout`.

- \(k\) is a field and `p : SplitPinning G` a split pinning of a connected
  reductive group \(G\) over \(\operatorname{Spec} k\). The morphisms
  \(C \xrightarrow{\pi} D \xrightarrow{d} G\) are the simply connected cover of
  the derived group followed by its inclusion, with proof
  `h : IsSimplyConnectedDerivedCover d π`. `q : p.DerivedCoverPinning d π h`
  is a compatible pinning of \(C\), `CD` Chevalley Lie data and `M` a
  Chevalley model of `q.pinning` over \(k\).
- \(Q\) is a Weyl-invariant integral quadratic form on the cocharacter lattice
  of `p`, `δ` a bisector datum of \(Q\), and
  `S : SteinbergTorusCover q M δ E` a central extension of \(G(k)\) by
  Milnor's \(K_2(k)\) with middle group \(E\).
- For a root \(\alpha\) of \(C\), `rootSL2Hom q M α : SL(2, k) →* G(k)` is the
  rank-one homomorphism `M.rootRankOne α` of the Chevalley model, followed by
  the pinned isomorphism from the Chevalley model onto \(C\) and the map
  \(C(k) \to G(k)\) induced by \(d \circ \pi\), written `π ≫ d` in Lean. It
  sends the upper and lower unitriangular matrices to the images of the
  Steinberg root generators of \(\alpha\) and \(-\alpha\). The coroot
  \(\alpha^\vee\) of \(G\) is matched with \(\alpha\) by `q.indexEquiv`, so
  \(Q(\alpha^\vee)\) is `Q.form (p.rootDatum.coroot (q.indexEquiv α))`.
- `rootKubotaSymbol Q α` is the Steinberg symbol
  \((a, b) \mapsto \{a, b\}^{-Q(\alpha^\vee)}\) with values in \(K_2(k)\), and
  `rootKubotaPushoutSymbol Q α s` the symbol
  \((a, b) \mapsto s(a, b)^{-Q(\alpha^\vee)}\) for a Steinberg symbol
  `s : SteinbergSymbol k A`.
- `KubotaCover t` is the central extension of \(\mathrm{SL}_2(k)\) defined by
  Kubota's factor set for a Steinberg symbol \(t\)
  (module `Langlands.Covering.BrylinskiDeligne.KubotaCover`). `inl`,
  `sectionMap` and `projection` (applied to `kubotaCocycle t`) are its central
  inclusion, its set-theoretic section and its map to \(\mathrm{SL}_2(k)\).
- `SplitK2CoverPushout.Cover S s`, with extension
  `SplitK2CoverPushout.extension S s` of \(G(k)\) by \(A\), is the push-out of
  `S.extension` along the homomorphism \(K_2(k) \to A\) induced by \(s\).
  `SplitK2CoverPushout.rootLift S s α t` is the image there of the root lift
  `S.rootLift α t`.
- The opposite root \(-\alpha\) is written
  `(chevalleySteinbergData CD .atLeastTwo).opposite α`.

## Proved theorems

- `Langlands.GroupScheme.IsSimplyConnected.isSimplyConnectedDerivedCover_id`:
  if a group scheme \(G\) over a field is simply connected
  (`IsSimplyConnected G`, which includes semisimplicity), then
  `IsSimplyConnectedDerivedCover (𝟙 G) (𝟙 G)`. The proof checks the three
  fields. \(G\) is connected reductive because it is semisimple. The identity
  is a closed subgroup homomorphism by `derivedSubgroup_total_admissible`.
  Its range is the full subgroup functor by `SubgroupFunctor.range_id`.
  The theorem `semisimplePerfect` identifies this range with the derived
  subgroup. The identity is a central isogeny because it is an isomorphism
  (`isCentralIsogeny_of_isIso`). For the universal property, a central isogeny
  \(f : H \to G\) from a semisimple \(H\) is an isomorphism because \(G\) is
  simply connected (`IsSimplyConnected.central_isogeny_isIso`). So the
  identity factors through \(f\) by \(f^{-1}\), and the factorization is unique
  because \(f\) is a monomorphism.
- `Langlands.GroupScheme.SpecialLinear.isSimplyConnectedDerivedCover_id n k`
  is the case \(G = \mathrm{SL}_n\) over \(k\), from
  `SpecialLinear.isSimplyConnected`.

`IsSimplyConnectedDerivedCover` is a proposition, so the two statements on
\(\mathrm{SL}_2\) below cover every proof of it for the identity morphisms.

The module also declares a local instance saying that the root datum of
`q.pinning` is reduced (from `q.pinning.isReduced`). The full Steinberg group
of \(C\) needs this instance.

## The statements

### `RankOneRootSL2HomBijectiveStatement`

This statement has a universe parameter for the field. For every field \(k\),
all data `p`, `d`, `π`, `h`, `q`, `CD`, `M` as above, if `π ≫ d : C ⟶ G` is
an isomorphism of group schemes (so \(G\) itself is semisimple and simply
connected) and the root datum of `q.pinning` has exactly two roots
(`Nat.card q.pinning.rootIndex = 2`, so the root system is of type
\(A_1\)), then `rootSL2Hom q M α` is bijective for every root \(\alpha\).

### `SpecialLinearTwoKubotaEquivStatement`

This statement has universe parameters for the field and for the group \(E\).
Let \(G = \mathrm{SL}_2\) over a field \(k\), the group scheme
`SpecialLinear.groupScheme (Fin 2) (CommRingCat.of k)`, with
\(D = C = G\), \(d = \pi = \mathrm{id}\) and the proof
`SpecialLinear.isSimplyConnectedDerivedCover_id (Fin 2) k`. Take every split
pinning `p` of \(G\), every compatible pinning `q`, all `CD`, `M`, \(Q\),
`δ`, every cover `S : SteinbergTorusCover q M δ E` and every root
\(\alpha\). Then there is a group isomorphism

\[
f : \mathrm{KubotaCover}\bigl((a, b) \mapsto \{a, b\}^{-Q(\alpha^\vee)}\bigr)
  \xrightarrow{\ \sim\ } E
\]

such that

1. \(f\) lies over `rootSL2Hom q M α`: the image of \(f(x)\) in \(G(k)\) is the
   image under `rootSL2Hom q M α` of the projection of \(x\) to
   \(\mathrm{SL}_2(k)\);
2. \(f\) is the identity on \(K_2(k)\): it sends `inl b` to
   `S.extension.inl b`;
3. \(f\) sends the section at
   \(\begin{pmatrix}1 & t\\ 0 & 1\end{pmatrix}\) to `S.rootLift α t`;
4. \(f\) sends the section at
   \(\begin{pmatrix}1 & 0\\ t & 1\end{pmatrix}\) to `S.rootLift (-α) t`.

### `SpecialLinearTwoKubotaPushoutEquivStatement`

This statement has universe parameters for the field, for \(E\) and for the
coefficient group \(A\). In the setting of the previous statement, take in
addition a commutative group \(A\) and a Steinberg symbol
`s : SteinbergSymbol k A`. Then there is a group isomorphism

\[
f : \mathrm{KubotaCover}\bigl((a, b) \mapsto s(a, b)^{-Q(\alpha^\vee)}\bigr)
  \xrightarrow{\ \sim\ } \texttt{SplitK2CoverPushout.Cover S s}
\]

that lies over `rootSL2Hom q M α`, is the identity on \(A\), and sends the
sections at the upper and lower unitriangular matrices of parameter \(t\) to
`SplitK2CoverPushout.rootLift S s α t` and
`SplitK2CoverPushout.rootLift S s (-α) t`.

Neither the field nor the symbol is restricted. When \(k\) is a
nonarchimedean local field containing a primitive \(n\)-th root of unity and
\(s\) is the Hilbert symbol of degree \(n\)
(`Langlands.KTheory.hilbertNormResidueSteinbergSymbol`), the statement
identifies the local cover of \(\mathrm{SL}_2(k)\) obtained from \(Q\) with
Kubota's cover. For \(Q(\alpha^\vee) = -1\) the symbol has the values of the
Hilbert symbol, which is the case of Kubota's factor set (2). For
\(Q(\alpha^\vee) = 1\) it has the values of the inverse Hilbert symbol
\(s(a, b)^{-1} = s(b, a)\). The statements concern abstract groups: no
topology is involved.

## Relation between the statements

The statement `RootKubotaRestrictionStatement` of
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestriction` gives, for any
\(G\), a homomorphism with properties 1–4 from Kubota's cover to \(E\). Its
push-out version `RootKubotaPushoutStatement` of
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionPushout` gives
the same into `SplitK2CoverPushout.Cover S s`. Properties 1 and 2 say that such
a homomorphism is a morphism of central extensions over `rootSL2Hom q M α` that
is the identity on the kernels. When `rootSL2Hom q M α` is bijective, such a
morphism is bijective. For \(G = \mathrm{SL}_2\) a split pinning has exactly two
roots, and `π ≫ d` is the identity. So the two isomorphism statements follow
from `RankOneRootSL2HomBijectiveStatement` together with the two homomorphism
statements. This module derives none of these implications.

## Mathematical origin

R. Steinberg, *Lectures on Chevalley Groups*, AMS 2016, source ID
`steinberg-2016-lectures-chevalley-groups` (PDF SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`),
Chapter 3, Corollary 6 and the exercise after it (printed p. 31, PDF p. 44),
give a homomorphism \(\varphi_\alpha\) from \(\mathrm{SL}_2\) onto the subgroup
generated by the root subgroups of \(\alpha\) and \(-\alpha\). It sends the
unitriangular matrices to \(x_{\pm\alpha}(t)\), its kernel is \(\{1\}\) or
\(\{\pm 1\}\), and it is an isomorphism when the group is universal (simply
connected). In rank one, these two root subgroups generate the whole group of
rational points of the split simply connected group. This gives
`RankOneRootSL2HomBijectiveStatement`.

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
K₂*, Publ. Math. IHÉS 94 (2001), source ID
`brylinski-deligne-2001-central-extensions`, SHA-256
`24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`, treat
\(G \cong \mathrm{SL}(2)\) in §11.1, printed pp. 72–73 (PDF pp. 68–69). There
(11.1.4) and (11.1.5) give Steinberg's cocycle on the torus as
\(\{a, b\}^{Q(\alpha^\vee)}\). In §12.1, printed p. 78 (PDF p. 74),
Proposition 12.2 and the paragraph after it show that the central extensions of
\(\mathrm{SL}(2)\) by \(K_2\) are classified by one integer.

T. Kubota, *Topological covering of SL(2) over a local field*, J. Math. Soc.
Japan 19 (1967), pp. 114–121, source ID
`kubota-1967-topological-covering-sl2`, SHA-256
`05a9e91bc8a2a7030163941d3cc5d1709c95979bcf08def60aec0e1019e0f92c`, defines on
printed p. 114 (PDF p. 1) the factor set (2) on \(\mathrm{SL}_2\) of a local
field, for the Hilbert symbol. `KubotaCover t` is the same construction for an
arbitrary field and an arbitrary Steinberg symbol \(t\). Its Steinberg lift
sends the torus defect \(h(a)h(b)h(ab)^{-1}\) to \(t(a, b)^{-1}\)
(`kubotaSteinbergLift_torusDefect`). This is why the symbols above carry the
exponent \(-Q(\alpha^\vee)\).

H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés*, Ann. Sci. ENS (4) 2 (1969), source ID
`matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`, notes after
Corollary 5.12, printed p. 31 (PDF p. 32), that Kubota proved part (a) of that
corollary directly for a local field and the norm residue symbol.

The cover `S` and the root lifts `S.rootLift α t` are extensions and elements
of abstract groups. They are not the algebraic \(K_2\)-torsors and the
trivializing sections over root subgroups that Brylinski and Deligne use.
