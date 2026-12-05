# The central extension of a split reductive group by \(K_2\) over every field

The module `Langlands.Covering.BrylinskiDeligne.SplitK2Cover` describes the
central extension of the rational points of a split connected reductive group
by Milnor \(K_2\) of the field through generators and relations. It builds
such an extension from the full Steinberg group of the simply connected cover
of the derived group and the bisector cover of the maximal torus. Over the
finite fields outside Steinberg's universality theorem it takes the group of
rational points itself. All declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`.

## Setting

- \(k\) is a field, with no restriction on its size or characteristic.
- `p : SplitPinning G` is a split pinning of a connected reductive group
  \(G\) over \(\operatorname{Spec}k\), with pinned maximal torus \(T\).
- \(C\xrightarrow{\pi}D\xrightarrow{d}G\) is the simply connected cover of
  the derived group followed by its inclusion
  (`IsSimplyConnectedDerivedCover d π`), and
  `q : p.DerivedCoverPinning d π h` is a compatible based pinning of \(C\).
  The torus of `q.pinning` is the preimage of \(T\).
- `CD` are Chevalley Lie data of the root datum of `q.pinning`, and `M` is a
  Chevalley model of `q.pinning` over \(k\).
- \(\mathrm{St}\) is the full Steinberg group
  `FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)`, with the
  relations (A), (B) and (B′) imposed together, and
  \(\mathrm{pr}:\mathrm{St}\to C(k)\) is
  `pinnedFullSteinbergProjection q.pinning M`. The root system of \(C\) may be
  reducible and may have components of rank one.
- `Q : WeylInvariantQuadraticForm p` is a Weyl-invariant integral quadratic
  form on the cocharacters of \(T\). `δ : BisectorDatum p Q` is a bisector
  datum \((D,\eta)\): a bilinear form \(D\) with \(D(y,y)=Q(y)\) and a
  homomorphism \(\eta\) from the coroot lattice to \(k^\times\).
- \(E_D\) is the bisector cover
  `TorusK2Cover.Extension p.isSplitTorus δ.bisector` of \(T(k)\): the set
  \(K_2(k)\times T(k)\) with the product twisted by the cocycle of \(D\)
  (`TorusK2Cover.groupExtension`). For a simple root \(\alpha\) and
  \(a\in k^\times\), `δ.torusCorootLift α a` is its element
  \((\{\eta(\alpha^\vee),a\},\alpha^\vee(a))\).
- `derivedMap` and `torusMap` (from
  `Langlands.Covering.BrylinskiDeligne.SplitReductiveCoverAssembly`) are the
  homomorphisms \(C(k)\to G(k)\) and \(T(k)\to G(k)\).

## Steinberg's condition on the field

`SteinbergFieldCondition q` says that \(k\) is infinite, or finite with more
than four elements and, when some simple root of \(C\) is orthogonal to all
other simple roots, not with nine elements. It is the field hypothesis of
`PinnedFullSteinbergUniversalStatement`, which `nonempty_fullKernelData`
passes it to unchanged. `finite_of_not_steinbergFieldCondition`: a field that
fails the condition is finite.

## The structure of a cover

`SteinbergTorusCover q M δ E`, for a group \(E\), consists of the following.

- `extension`: an extension of \(G(k)\) by \(K_2(k)\) with middle group
  \(E\), and `central`: the image of \(K_2(k)\) is central.
- `steinbergHom : St →* E` with `rightHom_steinbergHom`: it lies over
  \(\mathrm{St}\to C(k)\to G(k)\).
- `torusHom : E_D →* E` with `rightHom_torusHom`: it lies over
  \(E_D\to T(k)\to G(k)\); and `torusHom_inl`: on \(K_2(k)\) it is the
  inclusion of \(K_2(k)\) in \(E\).
- `steinbergHom_torusWord`: for every simple root \(\alpha\) of \(C\) and
  \(a\in k^\times\), the torus word
  \(h_\alpha(a)=w_\alpha(a)w_\alpha(-1)\), with
  \(w_\alpha(a)=x_\alpha(a)x_{-\alpha}(-a^{-1})x_\alpha(a)\)
  (`FullSteinbergGroup.torusWord`), goes to the image of
  \((\{\eta(\alpha^\vee),a\},\alpha^\vee(a))\), where \(\alpha^\vee\) is the
  matched simple coroot of \(G\) (`q.simpleEquiv`).
- `conj_steinbergHom`: for \(e\in E_D\) over \(t\in T(k)\) and
  \(g\in\mathrm{St}\), conjugation by the image of \(e\) sends the image of
  \(g\) to the image of \(t\cdot g\). Here
  `ambientFullSteinbergTorusAction q t` is the action on \(\mathrm{St}\) with
  \(x_\beta(c)\mapsto x_\beta(\beta_G(t)c)\), with \(\beta_G\) the matched
  root of \(G\).
- `generated`: every element of \(E\) is the image of some \(g\in\mathrm{St}\)
  times the image of some \(e\in E_D\).

For such a cover \(S\):

- `S.torusPullbackHom` is the map from \(E_D\) to the pullback of
  `S.extension` along \(T(k)\to G(k)\) given by `torusHom` and the projection
  of \(E_D\).
- `S.torusPullbackEquiv` is an equivalence of extensions of \(T(k)\) by
  \(K_2(k)\) from \(E_D\) to that pullback
  (`GroupExtension.Equiv.ofMonoidHom`). It is the identity on \(K_2(k)\) by
  `torusHom_inl`, and on \(T(k)\) by construction. So the cover restricts to
  the bisector cover on the torus.
- `S.mem_torusHom_range_iff`: an element of \(E\) is in the image of \(E_D\)
  exactly when its projection is in the image of \(T(k)\). Given
  \(x\) over the image of \(t=\mathrm{rightHom}(e)\), the element
  \(\mathrm{torusHom}(e)^{-1}x\) lies in the kernel, hence in the image of
  \(K_2(k)\), and \(x\) is the image of \(e\) times an element of \(K_2(k)\).

## The cover from the full Steinberg group

The module `Langlands.Covering.BrylinskiDeligne.SplitCoverFullSteinbergRootData`
bundles in `FullKernelData q M Q` the hypotheses that \(\mathrm{pr}\) is a
universal central extension, that a homomorphism
\(\phi:\ker\mathrm{pr}\to K_2(k)\) sends the torus defect
\(h_\beta(a)h_\beta(b)h_\beta(ab)^{-1}\) of every root \(\beta\) to
\(\{a,b\}^{Q(\beta_G^\vee)}\), and that `pinnedFullTorusDefectProjection` is
injective. From `K : FullKernelData q M Q` and a proof `hR` of
`SplitPinning.DerivedCoverRootEquivarianceStatement` it builds
`K.rootData hR`, the input of the simple-coroot comparison of the module
`Langlands.Covering.BrylinskiDeligne.SplitCoverCorootComparison`. Here
`K.Cover` is the pushout of \(\mathrm{St}\) along \(\phi\), a central
extension of \(C(k)\) by \(K_2(k)\).

`steinbergData δ K hR` is `SplitCoverCorootComparison.assemblyData (K.rootData hR) δ`.
It is an instance of `SplitCoverAssembly.Data`, whose `Cover` is the quotient
of the semidirect product \(\texttt{K.Cover}\rtimes E_D\) (with \(E_D\) acting
through \(T(k)\) by `K.torusAction`) by the antidiagonal copy of the overlap,
the preimage in `K.Cover` of the image of \(T(k)\).

`steinbergCover δ K hR : SteinbergTorusCover q M δ (steinbergData δ K hR).Cover`
has the following fields.

- `extension` and `central` are `SplitCoverCorootComparison.extension` and
  `SplitCoverCorootComparison.extension_central`.
- `steinbergHom` is the root factor composed with
  \(\mathrm{St}\to\texttt{K.Cover}\). It lies over \(G(k)\) by
  `SplitCoverAssembly.Data.projection_rootFactor`.
- `torusHom` is the torus factor. It lies over \(G(k)\) by
  `SplitCoverAssembly.Data.projection_torusFactor`, and its value on \(K_2(k)\)
  is the inclusion by definition of the extension.
- `steinbergHom_torusWord` is `SplitCoverCorootComparison.rootFactor_lift`:
  the lift of \(\alpha^\vee_{\mathrm{sc}}(a)\) in `K.rootData hR` is the image
  of \(h_\alpha(a)\), and the comparison sends it to
  `δ.torusCorootLift α a`.
- `conj_steinbergHom`: in any `SplitCoverAssembly.Data`, the torus factor of
  \(e\) conjugates the root factor of \(x\) to the root factor of
  \(\mathrm{action}(\mathrm{rightHom}\,e)(x)\) (`SemidirectProduct.inl_aut`).
  The action is `K.torusAction`, which on the image of \(g\in\mathrm{St}\) is
  the image of \(t\cdot g\) (`FullKernelData.torusEndomorphism_fromSteinberg`).
- `generated`: every element is the image of a pair \((x,e)\), and \(x\) is
  \(i(b)\,g\) with \(b\in K_2(k)\) and \(g\) in the image of \(\mathrm{St}\)
  (`FullKernelData.exists_eq`). In the quotient the root factor of \(i(b)\)
  is the torus factor of \(i(b)\) (both are the inclusion of \(b\), by
  `SplitCoverCorootComparison.rootPullbackEquiv`), and \(i(b)\) is central in
  `K.Cover`. So the element is the image of \(g\) times the torus factor of
  \(i(b)\,e\).

## The hypotheses from the statements on the full Steinberg group

`nonempty_fullKernelData` assumes the three propositions of the module
`Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergStatements`:

- `PinnedFullSteinbergPresentationStatement`: the full torus-defect quotient
  maps bijectively onto the rational points;
- `PinnedFullSteinbergUniversalStatement`: under Steinberg's condition the
  projection is a universal central extension;
- `PinnedFullSteinbergKernelSymbolStatement`: for every Weyl-invariant
  quadratic form on the cocharacters, some homomorphism from the kernel to
  \(K_2(k)\) sends the torus defect of every root \(\beta\) at \(a,b\) to
  \(\{a,b\}^{Q(\beta^\vee)}\).

It applies them to \(C\), which is simply connected
(`h.isSimplyConnectedCover.isSimplyConnected`), under `SteinbergFieldCondition q`.
The kernel statement is applied to `SplitCoverSteinbergRootData.coverForm q Q`,
the pullback of \(Q\) to the cocharacters of the torus of \(C\) (module
`Langlands.Covering.BrylinskiDeligne.SplitCoverKernelData`). Its value at a
coroot of \(C\) is \(Q\) at the matched coroot of \(G\)
(`coverForm_coroot`), which is the exponent `FullKernelData` asks for.
`fullKernelData` chooses such data.

## Finite fields

`pinnedFullSteinbergProjection_surjective`: if the full torus-defect
projection is surjective then so is \(\mathrm{pr}\), since \(\mathrm{pr}\) is
the quotient map to `FullTorusDefectQuotient` followed by that projection
(`pinnedFullTorusDefectProjection_comp`).

`finiteCover q M δ hP hR`, for a finite field \(k\), is a cover with
\(E=G(k)\). Its extension is `FiniteFieldK2Cover.groupExtension` (module
`Langlands.Covering.BrylinskiDeligne.FiniteFieldK2Cover`): the identity of
\(G(k)\) with the trivial map from \(K_2(k)\), which is injective because
\(K_2(k)\) is trivial (`MilnorK2.eq_one_of_finite`). The fields are as
follows.

- `steinbergHom` is \(\mathrm{St}\to C(k)\to G(k)\) and `torusHom` is
  \(E_D\to T(k)\to G(k)\). `torusHom_inl` holds because \(K_2(k)\) maps to
  \(1\) in \(T(k)\).
- `steinbergHom_torusWord`: \(h_\alpha(a)\) projects to the coroot point
  \(\alpha^\vee_{\mathrm{sc}}(a)\in C(k)\)
  (`pinnedFullSteinbergProjection_torusWord`). This point comes from the
  torus of \(C\), where it maps to the coroot point \(\alpha^\vee(a)\in T(k)\)
  of the matched simple coroot of \(G\)
  (`SplitCoverCorootComparison.scInclusion_scCoroot`,
  `SplitCoverCorootComparison.scToTorus_scCoroot`). The two routes from the
  torus of \(C\) to \(G(k)\), through \(C(k)\) and through \(T(k)\), agree.
  Hence the image of \(h_\alpha(a)\) in \(G(k)\) is the image in \(G(k)\) of
  \(\alpha^\vee(a)\in T(k)\). Since \(\alpha^\vee(a)\) is the projection of
  `δ.torusCorootLift α a` to \(T(k)\)
  (`BisectorDatum.rightHom_torusCorootLift`), this is also the image of
  `δ.torusCorootLift α a`.
- `conj_steinbergHom` is `FullKernelData.derivedMap_torusAction`, from
  `SplitPinning.DerivedCoverRootEquivarianceStatement`.
- `generated`: every element of \(G(k)\) is \(d(k)(\pi(k)(c))\) for some
  \(c\in C(k)\), that is `derivedMap coverChoice c`, times the image of a
  point of \(T(k)\) (`exists_derived_mul_torus`). The point \(c\) lifts to
  \(\mathrm{St}\) by the presentation statement and
  `pinnedFullSteinbergProjection_surjective`, and the torus point lifts to
  \(E_D\).

Only the presentation statement and the equivariance proposition are used
here, and the field is only assumed finite.

## Every field

`exists_steinbergTorusCover` assumes the three statements on the full
Steinberg group and `SplitPinning.DerivedCoverRootEquivarianceStatement`, and
gives a group \(E\) in the universe of \(k\) with a
`SteinbergTorusCover q M δ E`, for every field \(k\). Under Steinberg's
condition it is `steinbergCover` with `fullKernelData`. Otherwise \(k\) is
finite and it is `finiteCover`.

The module does not prove the four propositions it assumes. Nor does it prove
that two covers in the sense of `SteinbergTorusCover` are isomorphic, or
compare them with the extension that Brylinski and Deligne obtain from a
central extension of group schemes by the sheaf \(\mathbf K_2\).

## Relation to the sources

Brylinski and Deligne attach to a central extension of a split reductive
group \(\mathbf G\) by \(\mathbf K_2\) a central extension of \(\mathbf G(k)\)
by \(K_2(k)\). In §11 (opening, printed p. 72, and 11.1, printed p. 73), for
a split simply connected group, the extension is the one defined by a
Weyl-invariant quadratic form \(Q\) on the cocharacters. On the
\(\mathrm{SL}_2\) of a root \(\alpha\), the canonical section over \(N_1\) and
the elements \(s[n](\alpha^\vee(a))\) satisfy (11.1.4)–(11.1.5),
\(s[n](\alpha^\vee(a))s[n](\alpha^\vee(b))=s[n](\alpha^\vee(ab))\,\{a,b\}^{Q(\alpha^\vee)}\)
(printed p. 73). Proposition 11.3 (printed p. 75) describes conjugation of a
lift of \(t\in T\) by the canonical lift of \(n_\alpha\).

Gan and Gao (§2.4) write \(\tilde n_\alpha(t)=\tilde x_\alpha(t)\tilde
x_{-\alpha}(-t^{-1})\tilde x_\alpha(t)\) for the canonical lifts of the root
elements and \(s_\alpha(\alpha^\vee(t))=\tilde n_\alpha(t)\tilde
n_\alpha(-1)\); these are the images of the torus words \(h_\alpha(t)\) of
\(\mathrm{St}\). In §2.5 the extension of \(G\) is described by its pullback
to the simply connected cover \(G_{\mathrm{sc}}\), its restriction to \(T\) and
the identification of the two on the preimage torus. In §2.6 the torus part
is given by a bisector \(D\) and the identification by \(\eta\), and
Proposition 2.5 gives \(q\circ s_\alpha(\alpha^\vee(a))=(\alpha^\vee(a),\{\eta(\alpha^\vee),a\})\).
That is the relation `steinbergHom_torusWord`. The relation
`conj_steinbergHom` expresses that conjugation by a lift of \(t\in T(k)\)
acts on the lifts \(\tilde x_\beta(c)\) of the root elements as \(t\) acts on
\(x_\beta(c)\). Over each root subgroup \(U_\beta\) the extension has a unique
trivializing section (Brylinski–Deligne §11.1, from 3.2), and conjugation by a
lift of \(t\) carries it to a trivializing section over
\(tU_\beta t^{-1}=U_\beta\), hence to itself.

The fields of `SteinbergTorusCover` come from these sources as follows.

- `extension` and `central`: a central extension of \(\mathbf G\) by
  \(\mathbf K_2\) gives a central extension of \(G(k)\) by \(K_2(k)\)
  (Brylinski–Deligne, Introduction, printed pp. 5–6). Their motivating case
  is Matsumoto's central extension. For \(\mathbf G\) split, simple and simply
  connected, and setting aside some small groups over small finite fields,
  \(\mathbf G(k)\) equals its commutator subgroup and has a universal central
  extension (0.1), described by Steinberg. Its kernel carries an action of
  \(\mathbf G_{\mathrm{ad}}(k)\) whose coinvariants are \(K_2(k)\), and
  pushing (0.1) out along the quotient map from the kernel to these
  coinvariants gives Matsumoto's central extension (0.2) of \(\mathbf G(k)\)
  by \(K_2(k)\). `steinbergCover` makes the corresponding construction under
  the hypotheses bundled in `FullKernelData`, which do not require the root
  system to be irreducible: its first ingredient, `K.Cover`, is the pushout
  of \(\mathrm{St}\) along the symbol map \(\phi\). Over the fields that fail
  `SteinbergFieldCondition`, which are finite, `exists_steinbergTorusCover`
  uses `finiteCover` instead.
- `steinbergHom` and `rightHom_steinbergHom`: Gan–Gao §2.4–§2.5 work with the
  pullback of the extension to the simply connected cover and the canonical
  lifts \(\tilde x_\alpha\) of the root subgroups, the unique trivializing
  sections over \(U_{\pm}\) of Brylinski–Deligne §11.1. Here this pullback
  appears as a homomorphism from \(\mathrm{St}\) lying over
  \(\mathrm{St}\to C(k)\to G(k)\).
- `torusHom`, `rightHom_torusHom` and `torusHom_inl`: Gan–Gao §2.5 describe
  the extension through its restriction to \(T\). In §2.6 this restriction is
  realized by the bisector \(D\) as \(T\times K_2\) with the cocycle of \(D\),
  an extension of \(T(k)\) by the same \(K_2(k)\).
- `steinbergHom_torusWord`: Gan–Gao, Proposition 2.5, with
  \(s_\alpha(\alpha^\vee(t))=\tilde n_\alpha(t)\tilde n_\alpha(-1)\) from §2.4,
  as explained above.
- `conj_steinbergHom`: the uniqueness of the trivializing section over each
  root subgroup (Brylinski–Deligne §11.1, from 3.2), as explained above.
- `generated`: the extension is described by its pullback to the simply
  connected cover and its restriction to the torus (Gan–Gao §2.5). Every
  element of \(G(k)\) is the image of a point of \(C(k)\) times the image of a
  point of \(T(k)\) (`exists_derived_mul_torus`), and \(K_2(k)\) lies in the
  image of \(E_D\). So the two images generate \(E\) as soon as
  \(\mathrm{St}\) maps onto \(C(k)\), as it does under the presentation
  statement. The module does not derive this field from the others; the
  structure requires it.

Steinberg (Chapter 7, Theorem 10) proves the universality of the Steinberg
group of an indecomposable root system for \(|k|>4\), with \(|k|\ne 9\) in
rank one; this is where `SteinbergFieldCondition` comes from. Over a finite
field \(K_2(k)\) is trivial (Milnor, Corollary 9.13), so a central extension
of \(G(k)\) by \(K_2(k)\) is \(G(k)\) itself, and `finiteCover` covers the
finite fields excluded by that theorem.

## Sources

- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
  \(K_2\)*, Publ. Math. IHÉS 94 (2001), Introduction, (0.1)–(0.2), printed
  pp. 5–6 (PDF pp. 1–2), §11, opening, printed p. 72 (PDF p. 68), 11.1 with
  (11.1.4)–(11.1.5), printed p. 73 (PDF p. 69), and Proposition 11.3,
  printed p. 75 (PDF p. 71). `brylinski-deligne-2001-central-extensions`,
  SHA-256 `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`.
- W. T. Gan and F. Gao, *The Langlands–Weissman program for
  Brylinski–Deligne extensions*, Astérisque 398 (2018), §2.4–§2.6 and
  Proposition 2.5, printed pp. 197–201 (PDF pp. 215–219 of the retained file,
  which is the whole volume). `gan-gao-2018-langlands-weissman-program`,
  SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
- R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture
  Series 66 (2016), Chapter 7, Theorem 10, printed pp. 49–50 (PDF
  pp. 62–63). `steinberg-2016-lectures-chevalley-groups`, SHA-256
  `e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
- J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
  Studies 72 (1971), Corollary 9.13, printed p. 78 (PDF p. 82).
  `milnor-1971-introduction-algebraic-k-theory`, SHA-256
  `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
