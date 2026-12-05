# Restriction of a cover by K₂ to the SL₂ of a root

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestriction`
defines the homomorphism \(\mathrm{SL}_2(k) \to G(k)\) attached to a root and
states that the pullback of a central extension of \(G(k)\) by \(K_2(k)\)
along it is Kubota's cover of \(\mathrm{SL}_2(k)\) for a power of the Milnor
symbol. The statement is not proved in this module.

## Setting

Everything happens in the setting of `SteinbergTorusCover q M δ E` from
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`: \(k\) is a field, `p` a
split pinning of a connected reductive group \(G\) over \(k\), \(C \to D \to G\)
the simply connected cover of the derived group with a compatible pinning `q`,
`M` a Chevalley model of `q.pinning` with Chevalley Lie data `CD`, \(Q\) a
Weyl-invariant integral quadratic form on the cocharacter lattice of `p` and
`δ` a bisector datum of \(Q\). A cover `S : SteinbergTorusCover q M δ E` is a
central extension `S.extension` of \(G(k)\) by Milnor's \(K_2(k)\) together
with a map from the full Steinberg group of \(C\) and a map from the bisector
cover of the torus. For a root \(\alpha\) of \(C\), `S.rootLift α t` is the
image \(\tilde x_\alpha(t)\) of the Steinberg root generator \(x_\alpha(t)\)
(module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverWeylLifts`).

Roots of \(C\) are matched with roots of \(G\) by `q.indexEquiv`; below
\(\alpha^\vee\) denotes the coroot of \(G\) matched with \(\alpha\), so
\(Q(\alpha^\vee)\) is the integer `Q.form (p.rootDatum.coroot (q.indexEquiv α))`.

## Declarations

- `milnorSymbolZPow k m`, for an integer \(m\), is the Steinberg symbol
  \((a, b) \mapsto \{a, b\}^m\) on \(k^\times\) with values in \(K_2(k)\)
  (`milnorSymbolZPow_apply`). It is bimultiplicative and vanishes on
  \(a + b = 1\) because the Milnor symbol is.
- `rootSL2Hom q M α : SL(2, k) →* rationalPoints G` is the composite of the
  rank-one homomorphism `M.rootRankOne α` of the Chevalley model
  (`Langlands.GroupScheme.SplitExistence.SteinbergPoints`), the pinned
  isomorphism `q.pinning.chevalleyIso M` from the Chevalley model onto \(C\),
  and the map \(C(k) \to G(k)\) of the derived cover (`derivedMap`).
  `rootSL2Hom_upper` and `rootSL2Hom_lower` prove that it sends the
  unitriangular matrices
  \(\begin{pmatrix}1 & t\\ 0 & 1\end{pmatrix}\) and
  \(\begin{pmatrix}1 & 0\\ t & 1\end{pmatrix}\) to the images in \(G(k)\) of
  the root generators \(x_\alpha(t)\) and \(x_{-\alpha}(t)\) of the full
  Steinberg group under `pinnedFullSteinbergProjection` and `derivedMap`, that
  is, to the points over which \(\tilde x_\alpha(t)\) and
  \(\tilde x_{-\alpha}(t)\) lie.
- `rootKubotaSymbol Q α` is `milnorSymbolZPow k (−Q(α^∨))`, the symbol
  \((a, b) \mapsto \{a, b\}^{-Q(\alpha^\vee)}\).
- `kubotaSteinbergLift_torusDefect_rootKubotaSymbol` proves that in
  `KubotaCover (rootKubotaSymbol Q α)` (module
  `Langlands.Covering.BrylinskiDeligne.KubotaCover`) the Steinberg lift sends
  the torus defect \(h(a)h(b)h(ab)^{-1}\) of the Steinberg group of
  \(\mathrm{SL}_2\) to the central element \(\{a, b\}^{Q(\alpha^\vee)}\). This
  is `kubotaSteinbergLift_torusDefect`, which gives the inverse of the symbol,
  applied to \(\{a, b\}^{-Q(\alpha^\vee)}\).

## The statement

`RootKubotaRestrictionStatement`, with universe parameters for the field and
for the group \(E\), says: for every field \(k\), all data as above, every cover
`S : SteinbergTorusCover q M δ E` and every root \(\alpha\) of \(C\), there is a
group homomorphism

\[
f : \mathrm{KubotaCover}\bigl((a, b) \mapsto \{a, b\}^{-Q(\alpha^\vee)}\bigr) \to E
\]

such that

1. \(f\) lies over `rootSL2Hom q M α`: the image of \(f(x)\) in \(G(k)\) is the
   image under `rootSL2Hom q M α` of the projection of \(x\) to
   \(\mathrm{SL}_2(k)\);
2. \(f\) is the identity on \(K_2(k)\): it sends the central element \(b\) of
   Kubota's cover to `S.extension.inl b`;
3. \(f\) sends the section of Kubota's cover at
   \(\begin{pmatrix}1 & t\\ 0 & 1\end{pmatrix}\) to \(\tilde x_\alpha(t)\);
4. \(f\) sends the section at \(\begin{pmatrix}1 & 0\\ t & 1\end{pmatrix}\) to
   \(\tilde x_{-\alpha}(t)\), where \(-\alpha\) is the opposite root
   `(chevalleySteinbergData CD .atLeastTwo).opposite α`.

The field is not restricted. Conditions 1 and 2 say that \(f\) is a morphism of
central extensions from Kubota's cover to the pullback of `S.extension` along
`rootSL2Hom q M α` that is the identity on \(K_2(k)\) and on
\(\mathrm{SL}_2(k)\); such a morphism is an isomorphism of extensions. So the
statement identifies the restriction of the cover to the \(\mathrm{SL}_2\) of
\(\alpha\) with Kubota's cover for the symbol
\(\{a, b\}^{-Q(\alpha^\vee)}\), compatibly with the lifts of the root
elements. The module does not prove this consequence either.

## Mathematical origin

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
K₂*, Publ. Math. IHÉS 94 (2001), source ID
`brylinski-deligne-2001-central-extensions`, SHA-256
`24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`, §11.1,
printed pp. 72–73 (PDF pp. 68–69), treat the extension \(E\) of
\(\mathrm{SL}_2\) by \(K_2\) attached to \(Q\). For the section
\(s[n](h) = \widetilde{hn}\,\tilde n^{-1}\) over the torus they define
Steinberg's cocycle by (11.1.4), \(s[n](h_1)s[n](h_2) = s[n](h_1h_2)\,c(h_1, h_2)\),
and find in (11.1.5) that
\(c(\alpha^\vee(a), \alpha^\vee(b)) = \{a, b\}^{Q(\alpha^\vee)}\). In §11.2,
printed pp. 74–75 (PDF pp. 70–71), they apply this to the
\(\mathrm{SL}_2\)-subgroup \(S_\alpha\) of each root \(\alpha\) of a simply
connected group. In the cover `S`, the corresponding sections are the coroot
sections \(s_\alpha(a)\), images of Steinberg's \(h_\alpha(a) = w_\alpha(a)w_\alpha(-1)\),
and `CorootSectionCocycleStatement` of
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverWeylLifts` states
\(s_\alpha(a)s_\alpha(b) = s_\alpha(ab)\{a, b\}^{Q(\alpha^\vee)}\) for every root.

T. Kubota, *Topological covering of SL(2) over a local field*, J. Math. Soc.
Japan 19 (1967), pp. 114–121, source ID
`kubota-1967-topological-covering-sl2`, SHA-256
`05a9e91bc8a2a7030163941d3cc5d1709c95979bcf08def60aec0e1019e0f92c`, defines on
printed p. 114 (PDF p. 1) the factor set (2) on \(\mathrm{SL}_2\) for the
Hilbert symbol of a local field; `KubotaCover s` is the same construction for
an arbitrary field and an arbitrary Steinberg symbol \(s\), and its Steinberg
lift sends the torus defect to \(s(a, b)^{-1}\). With
\(s = \{\,,\,\}^{-Q(\alpha^\vee)}\) the two torus cocycles agree, which is why
the statement uses the exponent \(-Q(\alpha^\vee)\).

The torus defect formula for Kubota's cover comes from Matsumoto's factor set
on \(\mathrm{SL}_2\): H. Matsumoto, *Sur les sous-groupes arithmétiques des
groupes semi-simples déployés*, Ann. Sci. ENS (4) 2 (1969), source ID
`matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`,
Corollary 5.12(a), printed p. 31 (PDF p. 32).

Here \(\tilde x_\alpha(t)\) is the image of a Steinberg generator in an
extension of abstract groups, not the algebraic trivializing section over the
root subgroup used by Brylinski–Deligne; the module does not compare the two.
