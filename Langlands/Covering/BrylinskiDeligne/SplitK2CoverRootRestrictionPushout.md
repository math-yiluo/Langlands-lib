# Restriction of a pushed-out K₂ cover to the SL₂ of a root

The module
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionPushout`
states that if a central extension of \(G(k)\) by \(K_2(k)\) is pushed out
along a Steinberg symbol \(s\) with values in a commutative group \(A\), then
its pullback along the \(\mathrm{SL}_2\) of a root \(\alpha\) is Kubota's cover
of \(\mathrm{SL}_2(k)\) for the symbol \((a, b) \mapsto s(a, b)^{-Q(\alpha^\vee)}\).
For a local field and the Hilbert symbol, this is the identification of the
restriction of a Brylinski–Deligne cover to a root \(\mathrm{SL}_2\) with
Kubota's cover. The statement is not proved in this module.

## Setting

The notation is that of the modules
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestriction` and
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverPushout`.

- \(k\) is a field, `p : SplitPinning G` a split pinning of a connected
  reductive group \(G\) over \(\operatorname{Spec} k\),
  \(C \xrightarrow{\pi} D \xrightarrow{d} G\) the simply connected cover of the
  derived group followed by its inclusion, `q` a compatible pinning of \(C\),
  `CD` Chevalley Lie data and `M` a Chevalley model of `q.pinning` over \(k\),
  \(Q\) a Weyl-invariant integral quadratic form on the cocharacter lattice of
  `p` and `δ` a bisector datum of \(Q\).
- `S : SteinbergTorusCover q M δ E` is a central extension of \(G(k)\) by
  Milnor's \(K_2(k)\) with middle group \(E\), presented by its maps from the
  full Steinberg group of \(C\) and from the bisector cover of the torus.
- `s : SteinbergSymbol k A` is a Steinberg symbol: a map
  \(k^\times \times k^\times \to A\), multiplicative in each variable, with
  \(s(a, b) = 1\) whenever \(a + b = 1\). `MilnorK2.lift s : K₂(k) →* A` is the
  induced homomorphism.
- `SplitK2CoverPushout.Cover S s`, with the extension
  `SplitK2CoverPushout.extension S s` of \(G(k)\) by \(A\), is the push-out of
  `S.extension` along `MilnorK2.lift s`. `SplitK2CoverPushout.rootLift S s α t`
  is the image in the push-out of the lift \(\tilde x_\alpha(t)\) of the
  Steinberg root generator \(x_\alpha(t)\).
- For a root \(\alpha\) of \(C\), `rootSL2Hom q M α : SL(2, k) →* G(k)` is the
  homomorphism of the \(\mathrm{SL}_2\) of \(\alpha\), and \(\alpha^\vee\)
  denotes the coroot of \(G\) matched with \(\alpha\) by `q.indexEquiv`, so
  that \(Q(\alpha^\vee)\) is the integer
  `Q.form (p.rootDatum.coroot (q.indexEquiv α))`.
- `KubotaCover t`, for a Steinberg symbol \(t\) with values in \(A\), is the
  central extension of \(\mathrm{SL}_2(k)\) by \(A\) defined by Kubota's factor
  set for \(t\) (module `Langlands.Covering.BrylinskiDeligne.KubotaCover`);
  `inl` and `sectionMap` are its central inclusion and its set-theoretic
  section, and `projection` its map to \(\mathrm{SL}_2(k)\).

## Declarations

- `rootKubotaPushoutSymbol Q α s : SteinbergSymbol k A` is the image of the
  symbol `rootKubotaSymbol Q α` \(= \{\,,\,\}^{-Q(\alpha^\vee)}\) of
  `SplitK2CoverRootRestriction` under `MilnorK2.lift s`, formed with
  `MooreSymbol.symbolMap`.
- `rootKubotaPushoutSymbol_apply` proves that its value at \((a, b)\) is
  \(s(a, b)^{-Q(\alpha^\vee)}\).

The module also declares a local instance saying that the root datum of
`q.pinning` is reduced (from `q.pinning.isReduced`), which the full Steinberg
group of \(C\) needs.

## The statement

`RootKubotaPushoutStatement`, with universe parameters for the field, for the
group \(E\) and for the coefficient group \(A\), says: for every field \(k\),
all data as above, every cover `S : SteinbergTorusCover q M δ E`, every
Steinberg symbol `s : SteinbergSymbol k A` and every root \(\alpha\) of \(C\),
there is a group homomorphism

\[
f : \mathrm{KubotaCover}\bigl((a, b) \mapsto s(a, b)^{-Q(\alpha^\vee)}\bigr)
  \to \texttt{SplitK2CoverPushout.Cover S s}
\]

such that

1. \(f\) lies over `rootSL2Hom q M α`: the image of \(f(x)\) in \(G(k)\) is the
   image under `rootSL2Hom q M α` of the projection of \(x\) to
   \(\mathrm{SL}_2(k)\);
2. \(f\) is the identity on \(A\): it sends the central element \(a\) of
   Kubota's cover to `(SplitK2CoverPushout.extension S s).inl a`;
3. \(f\) sends the section of Kubota's cover at
   \(\begin{pmatrix}1 & t\\ 0 & 1\end{pmatrix}\) to
   `SplitK2CoverPushout.rootLift S s α t`;
4. \(f\) sends the section at \(\begin{pmatrix}1 & 0\\ t & 1\end{pmatrix}\) to
   `SplitK2CoverPushout.rootLift S s (-α) t`, where \(-\alpha\) is the opposite
   root `(chevalleySteinbergData CD .atLeastTwo).opposite α`.

Neither the field nor the symbol is restricted. Conditions 1 and 2 say that
\(f\) is a morphism of central extensions from Kubota's cover to the pullback
of the push-out along `rootSL2Hom q M α` that is the identity on \(A\) and on
\(\mathrm{SL}_2(k)\); such a morphism is an isomorphism of extensions. So the
statement identifies the restriction of the pushed-out cover to the
\(\mathrm{SL}_2\) of \(\alpha\) with Kubota's cover for
\(s(a, b)^{-Q(\alpha^\vee)}\), compatibly with the lifts of the root
elements. The module does not prove this consequence either.

### The Hilbert symbol

When \(k\) is a nonarchimedean local field containing a primitive \(n\)-th root
of unity, \(s\) can be the Hilbert symbol of degree \(n\),
`Langlands.KTheory.hilbertNormResidueSteinbergSymbol hζ`, with values in
`rootsOfUnity n k`; the statement then concerns the \(n\)-fold cover obtained
by pushing \(S\) out along the Hilbert symbol. If \(Q(\alpha^\vee) = -1\), the
symbol `rootKubotaPushoutSymbol Q α s` has the same values as the Hilbert
symbol, and its Kubota cover is the extension of \(\mathrm{SL}_2(k)\) by
\(\mu_n(k)\) defined by Kubota's factor set (2) with this Hilbert symbol in
place of \((\alpha, \beta)\). If \(Q(\alpha^\vee) = 1\), its values are those
of the inverse Hilbert symbol \(s(a, b)^{-1} = s(b, a)\). Kubota takes the
Hilbert symbol in Hasse's normalization (his reference [1]); this module does
not compare that normalization with the one of `hilbertNormResidue`, which is
defined with the arithmetic Artin map. Since \(s(b, a) = s(a, b)^{-1}\),
inverting the symbol or exchanging its arguments exchanges the two cases
\(Q(\alpha^\vee) = \mp 1\).

The statement concerns abstract groups only: it claims nothing about a
topology on the push-out or on Kubota's cover.

## Mathematical origin

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
K₂*, Publ. Math. IHÉS 94 (2001), source ID
`brylinski-deligne-2001-central-extensions`, SHA-256
`24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`, §11.1,
printed pp. 72–73 (PDF pp. 68–69), compute Steinberg's cocycle of the
extension of \(\mathrm{SL}_2\) by \(K_2\) attached to \(Q\) on the torus:
(11.1.4) and (11.1.5) give
\(c(\alpha^\vee(a), \alpha^\vee(b)) = \{a, b\}^{Q(\alpha^\vee)}\). In §11.2,
printed pp. 74–75 (PDF pp. 70–71), they apply this to the
\(\mathrm{SL}_2\)-subgroup \(S_\alpha\) of each root of a simply connected
group. Pushing the cocycle out along the map \(K_2(k) \to A\) induced by \(s\)
gives \(s(a, b)^{Q(\alpha^\vee)}\).

T. Kubota, *Topological covering of SL(2) over a local field*, J. Math. Soc.
Japan 19 (1967), pp. 114–121, source ID
`kubota-1967-topological-covering-sl2`, SHA-256
`05a9e91bc8a2a7030163941d3cc5d1709c95979bcf08def60aec0e1019e0f92c`, defines on
printed p. 114 (PDF p. 1) the factor set (2) on \(\mathrm{SL}_2\) for the
Hilbert symbol of a local field. `KubotaCover t` is the same construction for
an arbitrary field and an arbitrary Steinberg symbol \(t\), and its Steinberg
lift sends the torus defect \(h(a)h(b)h(ab)^{-1}\) to \(t(a, b)^{-1}\)
(`kubotaSteinbergLift_torusDefect`). For
\(t(a, b) = s(a, b)^{-Q(\alpha^\vee)}\) this is \(s(a, b)^{Q(\alpha^\vee)}\),
the pushed-out cocycle above, which is why the statement uses the exponent
\(-Q(\alpha^\vee)\).

The torus defect formula for Kubota's cover comes from Matsumoto's factor set
on \(\mathrm{SL}_2\): H. Matsumoto, *Sur les sous-groupes arithmétiques des
groupes semi-simples déployés*, Ann. Sci. ENS (4) 2 (1969), source ID
`matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`,
Corollary 5.12(a), printed p. 31 (PDF p. 32).

The statement is the push-out of `RootKubotaRestrictionStatement` of
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestriction` along
`MilnorK2.lift s`; this module does not derive it from that statement. As
there, `SplitK2CoverPushout.rootLift S s α t` is the image of a Steinberg
generator in an extension of abstract groups, not the algebraic trivializing
section over the root subgroup used by Brylinski–Deligne.
