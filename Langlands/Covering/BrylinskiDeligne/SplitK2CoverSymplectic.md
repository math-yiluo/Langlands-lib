# Covers of Sp₂ᵣ: quadratic forms of type C and splitting of push-outs

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverSymplectic`
states four propositions and does not prove them:

- `TypeCQuadraticFormStatement`: the Weyl-invariant integral quadratic forms
  of a root datum of type \(C_{r+1}\) whose coroots span the cocharacter
  lattice;
- `KubotaCoverSplitIffStatement`: Kubota's cover of \(\mathrm{SL}_2(F)\) for a
  Steinberg symbol \(s\) has a homomorphic section only when \(s\) is trivial;
- `PushoutSplittingSymbolStatement`: if the push-out of a split \(K_2\) cover
  along a Steinberg symbol \(s\) has a homomorphic section, then
  \(s^{Q(\alpha^\vee)}\) is trivial for every root \(\alpha\);
- `PushoutSplitIffOfCorootValueOneStatement`: if \(Q(\alpha^\vee) = 1\) for
  some root \(\alpha\), the push-out along \(s\) has a homomorphic section
  exactly when \(s\) is trivial.

None of the four is proved in the module, and none is assumed as an axiom. The
module proves one theorem, `symplecticPushout_split_iff`, which takes the first
and the last statement as explicit hypotheses: the case of the symplectic group
\(\mathrm{Sp}_{2(r+1)}\) with the quadratic form taking the value \(1\) at the
coroot of the long simple root.

## Setting

The notation is that of the modules
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`,
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverPushout` and
`Langlands.Covering.BrylinskiDeligne.KubotaCover`.

- \(k\) is a field and `p : SplitPinning G` a split pinning of a connected
  reductive group \(G\) over \(\operatorname{Spec} k\). The morphisms
  \(C \xrightarrow{\pi} D \xrightarrow{d} G\) are the simply connected cover of
  the derived group followed by its inclusion, with proof
  `h : IsSimplyConnectedDerivedCover d π`. `q : p.DerivedCoverPinning d π h`
  is a compatible pinning of \(C\), `CD` Chevalley Lie data and `M` a
  Chevalley model of `q.pinning` over \(k\).
- \(Q\) is a Weyl-invariant integral quadratic form on the cocharacter lattice
  of `p` (`WeylInvariantQuadraticForm p`), `δ` a bisector datum of \(Q\), and
  `S : SteinbergTorusCover q M δ E` a central extension of \(G(k)\) by
  Milnor's \(K_2(k)\) with middle group \(E\).
- For a root \(\alpha\) of \(C\) (an element of `q.pinning.rootIndex`),
  \(\alpha^\vee\) is the coroot of \(G\) matched with \(\alpha\) by
  `q.indexEquiv`, so \(Q(\alpha^\vee)\) is the integer
  `Q.form (p.rootDatum.coroot (q.indexEquiv α))`.
- For a commutative group \(A\) and a Steinberg symbol
  `s : SteinbergSymbol k A`, `SplitK2CoverPushout.Cover S s` with the
  extension `SplitK2CoverPushout.extension S s` of \(G(k)\) by \(A\) is the
  push-out of `S.extension` along the homomorphism \(K_2(k) \to A\) induced by
  \(s\). A *homomorphic section* of it is a group homomorphism
  \(\sigma : G(k) \to\) `SplitK2CoverPushout.Cover S s` with
  `(SplitK2CoverPushout.extension S s).rightHom (σ g) = g` for all \(g\).
- `KubotaCover s` is the central extension of \(\mathrm{SL}_2(F)\) by \(A\)
  defined by Kubota's factor set `kubotaCocycle s` for a Steinberg symbol
  `s : SteinbergSymbol F A`; `projection (kubotaCocycle s)` is its map to
  \(\mathrm{SL}_2(F)\).

The module uses the trivial action of a group on a coefficient group
(`Langlands.trivialCoefficientAction`) as a local instance, as the modules it
builds on do.

## The statements

### `TypeCQuadraticFormStatement`

This statement has one universe parameter, for the index type and the two
lattices. Let `P : RootDatum I X Y` be a reduced root datum with a finite index
type \(I\), whose coroots span the cocharacter lattice \(Y\)
(`P.corootSpan ℤ = ⊤`). Let `b : P.Base` be a base and
`e : b.support ≃ Fin (r + 1)` a numbering of its simple roots such that
`P.pairing i j = CartanMatrix.C (r + 1) (e i) (e j)` for all simple roots
\(i, j\). Then:

1. for every integer \(m\) there is exactly one integral quadratic form \(Q\)
   on \(Y\) (`QuadraticForm ℤ Y`) that is invariant under every coreflection
   (`Q (P.coreflection i y) = Q y` for all roots \(i\) and all \(y\)) and has
   \(Q(\alpha_{\mathrm{last}}^\vee) = m\);
2. every quadratic form \(Q\) on \(Y\) invariant under every coreflection takes
   the value \(Q(\alpha_{\mathrm{last}}^\vee)\) at the coroot of every root
   \(\alpha_i\) such that \(\langle \alpha_i, \alpha_j^\vee\rangle\) is even for
   every root \(\alpha_j\), and the value \(2\,Q(\alpha_{\mathrm{last}}^\vee)\)
   at the coroot of every root \(\alpha_i\) such that
   \(\langle \alpha_i, \alpha_j^\vee\rangle\) is odd for some root
   \(\alpha_j\).

Here \(\alpha_{\mathrm{last}}\) is the simple root numbered `Fin.last r`.

**The convention of `CartanMatrix.C`.** `P.pairing i j` is
\(\langle \alpha_i, \alpha_j^\vee\rangle\). Mathlib's matrix
`CartanMatrix.C n` (`Mathlib/LinearAlgebra/Matrix/Cartan/Basic.lean`) has the
entries \(2\) on the diagonal, \(-1\) at \((i, i + 1)\) for every \(i\),
\(-1\) at \((i + 1, i)\) for \(i + 1 < n - 1\), \(-2\) at \((n - 1, n - 2)\)
and \(0\) elsewhere; its transpose is `CartanMatrix.B n`. So for \(r \ge 1\)

\[
\langle \alpha_{\mathrm{last}}, \alpha_{\mathrm{last}-1}^\vee\rangle = -2,
\qquad
\langle \alpha_{\mathrm{last}-1}, \alpha_{\mathrm{last}}^\vee\rangle = -1,
\]

and \(\alpha_{\mathrm{last}}\) is the long simple root: if
\(\langle \alpha, \beta^\vee\rangle = -2\) and
\(\langle \beta, \alpha^\vee\rangle = -1\), then
\(|\alpha|^2 = 2|\beta|^2\). The other simple roots are short. For \(r = 0\)
the matrix is \((2)\), the datum is of type \(A_1 = C_1\) and its one simple
root counts as long.

**The values \(1\) and \(2\).** In type \(C_n\) the roots of the first kind in
part 2 are the long roots and those of the second kind the short roots. In the
usual coordinates \(X = Y = \mathbb{Z}^n\), the long roots are \(\pm 2e_i^*\)
with coroots \(\pm e_i\), the short roots are \(\pm e_i^* \pm e_j^*\)
(\(i \ne j\)) with coroots \(\pm e_i \pm e_j\), and the Weyl group acts by
signed permutations. The coroots of the long roots are thus the short coroots
and those of the short roots the long coroots. The invariant forms are
\(m \sum_i y_i^2\), with value \(m\) at the short coroots \(\pm e_i\) and
\(2m\) at the long coroots \(\pm e_i \pm e_j\). For \(m = 1\), the form of the
theorem below, the values are \(1\) at the coroots of the long roots and \(2\)
at the coroots of the short roots. For \(r = 0\) every root is of the first
kind and the second half of part 2 is empty.

### `KubotaCoverSplitIffStatement`

This statement has universe parameters for the field and for the coefficient
group. For every field \(F\), every commutative group \(A\) and every Steinberg
symbol `s : SteinbergSymbol F A`, Kubota's cover `KubotaCover s` has a
homomorphic section, that is, a group homomorphism
\(\sigma : \mathrm{SL}_2(F) \to\) `KubotaCover s` with
`projection (kubotaCocycle s) (σ g) = g` for all \(g\), if and only if
\(s(a, b) = 1\) for all \(a, b \in F^\times\).

The field and the symbol are not restricted. When \(s\) is trivial the factor
set is identically \(1\) and \(g \mapsto (1, g)\) is a section. For the converse
there are two cases. If \(F\) has at least four elements, the Steinberg group of
\(\mathrm{SL}_2(F)\) is perfect, so a section would make the lift
`kubotaSteinbergLift s` of the Steinberg group factor through
\(\mathrm{SL}_2(F)\). That lift sends the torus defect
\(h(a)h(b)h(ab)^{-1}\) to \(s(a, b)^{-1}\) (`kubotaSteinbergLift_torusDefect`),
and the defect maps to \(1\) in \(\mathrm{SL}_2(F)\). If \(F\) has two or three
elements, every Steinberg symbol on \(F\) is trivial. This module proves
neither case.

### `PushoutSplittingSymbolStatement`

This statement has universe parameters for the field, for \(E\) and for \(A\).
For every field \(k\), all data `p`, `d`, `π`, `h`, `q`, `CD`, `M`, \(Q\), `δ`
as above, every cover `S : SteinbergTorusCover q M δ E`, every Steinberg symbol
`s : SteinbergSymbol k A` and every homomorphic section \(\sigma\) of
`SplitK2CoverPushout.extension S s`,

\[
s(a, b)^{Q(\alpha^\vee)} = 1
\]

for every root \(\alpha\) of \(C\) and all \(a, b \in k^\times\).

The expected argument goes through the \(\mathrm{SL}_2\) of the root
\(\alpha\). By Brylinski–Deligne (11.1.4)–(11.1.5) (see below), the torus
cocycle of the restriction of a central extension by \(K_2\) to that
\(\mathrm{SL}_2\) is \(\{a, b\}^{Q(\alpha^\vee)}\). After the push-out along
\(s\), this should give a homomorphism \(f\) from Kubota's cover for the symbol
\((a, b) \mapsto s(a, b)^{-Q(\alpha^\vee)}\) (the argument below works equally
for the opposite sign) to the push-out, lying over
the homomorphism \(\mathrm{SL}_2(k) \to G(k)\) of the root and equal to the
identity on \(A\). Given a section \(\sigma\),
\(x \mapsto f(x)\,\sigma(\varphi(x))^{-1}\), with \(\varphi(x)\) the image of
\(x\) in \(G(k)\), is a homomorphism to the central subgroup \(A\) that is the
identity on \(A\); its kernel maps isomorphically onto \(\mathrm{SL}_2(k)\),
which gives a section of that Kubota cover. So `KubotaCoverSplitIffStatement`
gives \(s(a, b)^{-Q(\alpha^\vee)} = 1\). This module neither constructs \(f\)
nor carries out the argument.

### `PushoutSplitIffOfCorootValueOneStatement`

This statement has the same universe parameters as the previous one. In the
same setting, if \(Q(\alpha^\vee) = 1\) for some root \(\alpha\) of \(C\), then
`SplitK2CoverPushout.extension S s` has a homomorphic section if and only if
\(s(a, b) = 1\) for all \(a, b \in k^\times\).

One direction is the case \(Q(\alpha^\vee) = 1\) of
`PushoutSplittingSymbolStatement`. For the other, when \(s\) is trivial the
homomorphism \(K_2(k) \to A\) is trivial. The image of \(E\) in the push-out
then meets \(A\) only in \(1\) and maps isomorphically onto \(G(k)\). This
module proves neither direction.

## The proved theorem

`symplecticPushout_split_iff` takes as hypotheses `TypeCQuadraticFormStatement`
and `PushoutSplitIffOfCorootValueOneStatement`, at the universe of the field
\(k\) and at the universes of \(k\), \(E\) and \(A\) respectively. For every
field \(k\) and every natural number \(r\), let \(G = \mathrm{Sp}_{2(r+1)}\)
over \(k\), the group scheme
`SymplecticMatrix.groupScheme (Fin (r + 1)) (CommRingCat.of k)`. The theorem
gives a split pinning `p` of \(G\) and a numbering
`e : p.base.support ≃ Fin (r + 1)` of its simple roots with these properties:

- the coroots of `p` span the cocharacter lattice;
- the pairings of the simple roots form the Cartan matrix
  `CartanMatrix.C (r + 1)`.

It also gives a Weyl-invariant quadratic form \(Q\)
(`WeylInvariantQuadraticForm p`) with \(Q(\alpha_{\mathrm{last}}^\vee) = 1\).
For every choice of the remaining data `D`, `C`, `d`, `π`, `h`, `q`, `CD`,
`M`, `δ`, every cover `S : SteinbergTorusCover q M δ E` and every Steinberg
symbol \(s\), the push-out `SplitK2CoverPushout.extension S s` then has a
homomorphic section if and only if \(s\) is trivial. Neither the field nor the
symbol is restricted.

The proof takes `p` and `e` from
`Langlands.GroupScheme.SymplecticMatrix.TypeCPinning.exists_splitPinning`
(for rank \(r + 1\)). It takes the form with value \(1\) from part 1 of
`TypeCQuadraticFormStatement` for the root datum of `p`, which is reduced by
`SplitPinning.isReduced`. It turns that form into a
`WeylInvariantQuadraticForm p` by `isWeylInvariant_iff_coreflection`. Finally
it applies `PushoutSplitIffOfCorootValueOneStatement` at the root of \(C\)
matched by `q.indexEquiv` with the last simple root of `p`.

By part 2 of `TypeCQuadraticFormStatement`, this \(Q\) takes the value \(1\) at
the coroots of the long roots and \(2\) at the coroots of the short roots.

## The quadratic Hilbert symbol and the metaplectic cover

Let \(F\) be a nonarchimedean local field (`IsNonarchimedeanLocalField F`) of
characteristic other than \(2\), so that \(-1\) is a primitive square root of
unity, and let `hζ : (primitiveRoots 2 F).Nonempty`. The quadratic Hilbert
symbol `Langlands.KTheory.hilbertNormResidueSteinbergSymbol hζ` is a Steinberg
symbol with values in `rootsOfUnity 2 F`, that is \(\{\pm 1\}\). It is not
trivial: by `Langlands.KTheory.hilbertNormResidueSurjectivity`, for a
uniformizer \(\pi\) the map \(a \mapsto (a, \pi)_2\) is onto, so it takes the
value \(-1\). For a cover `S` of \(\mathrm{Sp}_{2(r+1)}(F)\), the Library
defines this push-out as `LocalSplitCover.Cover hζ S`. Under the hypotheses
of `symplecticPushout_split_iff` and for the form \(Q\) it provides,
`LocalSplitCover.extension hζ S` has no homomorphic section.

This push-out, for \(G = \mathrm{Sp}_{2(r+1)}\), the form \(Q\) with value
\(1\) at the coroot of the long simple root and \(n = 2\), is the case that Gan
and Gao relate to the classical metaplectic double cover of
\(\mathrm{Sp}_{2(r+1)}\) (§16.1.2 and §16.3, see below). This module does not
identify the push-out with Weil's metaplectic group or with any other model of
the metaplectic double cover, and it does not formalize Moore's uniqueness of
that cover. Nothing about topology is claimed: the statements and the theorem
concern abstract groups, and a homomorphic section is any group homomorphism,
continuous or not.

## Mathematical origin

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), source ID
`gan-gao-2018-langlands-weissman-program`, SHA-256
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`. In
§16.1.2, printed p. 265 (one-based PDF p. 283), they describe \(\mathrm{Sp}_{2r}\)
with simple coroots \(\alpha_1^\vee, \dots, \alpha_r^\vee\), \(\alpha_1^\vee\)
the short one (so \(\alpha_1\) is the long simple root), take \(n = 2\), and
describe the double cover of \(\mathrm{Sp}_{2r}\) as determined by the unique
Weyl-invariant quadratic form \(Q\) on \(Y\) with \(Q(\alpha_1^\vee) = 1\);
then \(Q(\alpha_i^\vee) = 2\) for \(2 \le i \le r\). In §16.3, printed p. 268 (PDF p. 286), they take covers of
\(\mathrm{GSp}_{2r}\) whose restriction to \(\mathrm{Sp}_{2r}\) has
\(Q(\alpha_r^\vee) = 1\) and \(Q(\alpha_i^\vee) = 2\) for \(i < r\), with
\(\alpha_r = 2e_r^* - e_0^*\) the long simple root, and state that for
\(n = 2\) they restrict to the classical metaplectic double cover of
\(\mathrm{Sp}_{2r}\). Their numbering in §16.1.2 puts the long simple root
first; Mathlib's `CartanMatrix.C`, and §16.3, put it last. Their rank \(r\) is
the rank \(r + 1\) of the theorem. `TypeCQuadraticFormStatement` records the
uniqueness and the values at all coroots, not only the simple ones.

T. Kubota, *Topological covering of SL(2) over a local field*, J. Math. Soc.
Japan 19 (1967), pp. 114–121, source ID
`kubota-1967-topological-covering-sl2`, SHA-256
`05a9e91bc8a2a7030163941d3cc5d1709c95979bcf08def60aec0e1019e0f92c`, proves in
§3, printed pp. 119–120 (PDF pp. 6–7), that his cover of \(\mathrm{SL}_2\) of a
local field for the Hilbert symbol of degree \(m\) is not split: there is no
map \(s\) from \(\mathrm{SL}_2\) to the \(m\)-th roots of unity whose
coboundary is his factor set. The argument uses no continuity of \(s\).
`KubotaCoverSplitIffStatement` states a splitting criterion for arbitrary
fields and Steinberg symbols. The route sketched above uses the Steinberg
group and the torus defect.

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
K₂*, Publ. Math. IHÉS 94 (2001), source ID
`brylinski-deligne-2001-central-extensions`, SHA-256
`24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`, §11.1,
printed pp. 72–73 (PDF pp. 68–69). For \(G \cong \mathrm{SL}(2)\) and the
central extension of \(G\) by \(K_2\) defined by \(Q\), they define a section
over the torus by the trijection (11.1.1)–(11.1.2) and Steinberg's cocycle by
(11.1.4), and they show in (11.1.5) that
\(c(\alpha^\vee(a), \alpha^\vee(b)) = Q(\alpha^\vee)\{a, b\}\), written
additively in \(K_2\). Applied to the \(\mathrm{SL}_2\) of a root, this is what
reduces `PushoutSplittingSymbolStatement` to Kubota's cover.
`PushoutSplittingSymbolStatement` and
`PushoutSplitIffOfCorootValueOneStatement` combine it with Kubota's
non-splitting. They are stated here for abstract central extensions of the
groups of rational points.
