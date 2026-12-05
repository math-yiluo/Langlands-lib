# Root, Weyl and coroot lifts in the \(K_2\) cover of a split reductive group

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverWeylLifts` defines,
for every cover of a split reductive group by \(K_2\) in the sense of
`SteinbergTorusCover`, the lifts \(\tilde x_\alpha(t)\), \(\tilde n_\alpha(a)\)
and the sections \(s_\alpha(a)\) that Brylinski and Deligne use in §11 of their
paper, and Gan and Gao in §2.4 of theirs. It proves their elementary relations:
the trijection of Tits, conjugation by the torus, and the conjugation formula of
Brylinski–Deligne, Proposition 11.3. It proves Steinberg's cocycle formula
\(s_\alpha(a)s_\alpha(b)=s_\alpha(ab)\{a,b\}^{Q(\alpha^\vee)}\) for simple
roots \(\alpha\). The same formula for every root is stated as the `Prop`
`CorootSectionCocycleStatement`; this module does not prove it for roots that
are not simple. All declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`, and those about a cover
`S` in its subnamespace `SteinbergTorusCover`.

The lift \(\tilde x_\alpha(t)\) here is defined as the image of a Steinberg
generator in an extension \(E\) of abstract groups. It is not the algebraic
trivializing section of Brylinski–Deligne, the unique splitting over the root
subgroup of their central extension of sheaves of groups on the big Zariski
site of \(\operatorname{Spec}k\) by the \(\mathbf K_2\) sheaf, and this module
does not compare the two (see the last section).

## Setting

The notation is that of the module
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`.

- \(k\) is a field, with no restriction on its size or characteristic.
- `p : SplitPinning G` is a split pinning of a connected reductive group \(G\)
  over \(\operatorname{Spec}k\), with pinned maximal torus \(T\).
- \(C\xrightarrow{\pi}D\xrightarrow{d}G\) is the simply connected cover of the
  derived group followed by its inclusion, and `q : p.DerivedCoverPinning d π h`
  is a compatible based pinning of \(C\). A root \(\alpha\) of \(C\) is matched
  with a root \(\alpha_G\) of \(G\) (`ambientRoot q α`), whose coroot is
  \(\alpha_G^\vee\) (`p.rootDatum.coroot (q.indexEquiv α)`).
- `CD` are Chevalley Lie data of the root datum of `q.pinning`, and `M` is a
  Chevalley model of `q.pinning` over \(k\).
- \(\mathrm{St}\) is the full Steinberg group
  `FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)`, with root
  generators \(x_\alpha(t)\), Weyl words
  \(w_\alpha(a)=x_\alpha(a)\,x_{-\alpha}(-a^{-1})\,x_\alpha(a)\) and torus words
  \(h_\alpha(a)=w_\alpha(a)\,w_\alpha(-1)\), for roots \(\alpha\) of \(C\),
  \(t\in k\) and \(a\in k^\times\). The opposite root \(-\alpha\) is
  `(chevalleySteinbergData CD .atLeastTwo).opposite α`.
- \(Q\) is a Weyl-invariant quadratic form on the cocharacters of \(T\), `δ` a
  bisector datum for \(Q\), and \(E_D\) the bisector cover of \(T(k)\) by
  \(K_2(k)\) (`TorusK2Cover.Extension p.isSplitTorus δ.bisector`).
- `S : SteinbergTorusCover q M δ E` is a central extension
  \(1\to K_2(k)\to E\to G(k)\to1\) with homomorphisms
  `S.steinbergHom : St →* E` and `S.torusHom : E_D →* E` over \(G(k)\), as in
  the structure `SteinbergTorusCover`.

## Definitions

- `S.rootLift α t` is \(\tilde x_\alpha(t)\), the image of the root generator
  \(x_\alpha(t)\) under `S.steinbergHom`.
- `S.weylLift α a` is \(\tilde n_\alpha(a)\), the image of the Weyl word
  \(w_\alpha(a)\).
- `S.corootSection α a` is \(s_\alpha(a)\), the image of the torus word
  \(h_\alpha(a)\).

`rightHom_rootLift`, `rightHom_weylLift` and `rightHom_corootSection`: each
lies over the image in \(G(k)\) of the corresponding element of \(\mathrm{St}\)
under `pinnedFullSteinbergProjection q.pinning M` followed by `derivedMap`.
These follow from the field `S.rightHom_steinbergHom`.

## Root lifts

- `rootLift_add`: \(\tilde x_\alpha(s)\tilde x_\alpha(t)=\tilde x_\alpha(s+t)\),
  the image of the additivity relation of the full Steinberg group.
- `rootLift_zero`: \(\tilde x_\alpha(0)=1\).
- `rootLift_neg`: \(\tilde x_\alpha(-t)=\tilde x_\alpha(t)^{-1}\).

## Weyl lifts and the trijection of Tits

- `weylLift_eq`:
  \(\tilde n_\alpha(a)=\tilde x_\alpha(a)\,\tilde x_{-\alpha}(-a^{-1})\,\tilde x_\alpha(a)\).
- `weylLift_neg`: \(\tilde n_\alpha(-a)=\tilde n_\alpha(a)^{-1}\). In
  \(\mathrm{St}\) this is `SteinbergPresentationData.weylWord_neg_of_additive`
  applied to the additivity relation.
- `weylLift_mul_rootLift_mul`: the image of the relation (B′),
  \(\tilde n_\alpha(a)\,\tilde x_\alpha(u)\,\tilde n_\alpha(-a)=\tilde x_{-\alpha}(-a^{-2}u)\).
- `conj_weylLift_rootLift`: equivalently, conjugation by \(\tilde n_\alpha(a)\)
  sends \(\tilde x_\alpha(u)\) to \(\tilde x_{-\alpha}(-a^{-2}u)\).
- `weylLift_eq_opposite`: the trijection of Tits,
  \(\tilde n_\alpha(a)=\tilde x_{-\alpha}(-a^{-1})\,\tilde x_\alpha(a)\,\tilde x_{-\alpha}(-a^{-1})\).
  The proof conjugates \(\tilde x_\alpha(a)\) by \(\tilde n_\alpha(-a)\), which
  gives \(\tilde n_\alpha(a)^{-1}\tilde x_\alpha(a)\tilde n_\alpha(a)=
  \tilde x_{-\alpha}(-a^{-1})\), and substitutes `weylLift_eq` on both sides.

## Coroot sections

- `corootSection_eq`: \(s_\alpha(a)=\tilde n_\alpha(a)\,\tilde n_\alpha(-1)\),
  the image of the definition of \(h_\alpha(a)\).
- `corootSection_eq_mul_inv`: \(s_\alpha(a)=\tilde n_\alpha(a)\,\tilde n_\alpha(1)^{-1}\),
  by `weylLift_neg`.
- `corootSection_simple`: for a simple root \(\alpha_i\),
  \(s_{\alpha_i}(a)\) is the image under `S.torusHom` of
  `δ.torusCorootLift (q.simpleEquiv i) a`, the element
  \((\{\eta(\alpha_i^\vee),a\},\alpha_i^\vee(a))\) of \(E_D\), whose first
  component is in \(K_2(k)\) and second in \(T(k)\). This is the field
  `S.steinbergHom_torusWord`.
- `corootSection_mul_simple`: **Steinberg's cocycle at a simple root**,
  \(s_{\alpha_i}(a)\,s_{\alpha_i}(b)=s_{\alpha_i}(ab)\,\{a,b\}^{Q(\alpha_i^\vee)}\),
  with \(\{a,b\}\) the Milnor symbol in \(K_2(k)\) mapped into \(E\) by
  `S.extension.inl`. It follows from `corootSection_simple`, the product law
  `BisectorDatum.torusCorootLift_mul` of the coroot lifts in \(E_D\), and the
  field `S.torusHom_inl`.

## Conjugation by the torus

Let \(e\in E_D\) lie over \(t\in T(k)\), and write \(\tilde t=\)
`S.torusHom e` and \(c=\alpha_G(t)\in k^\times\)
(`p.charEval (ambientRoot q α) t`).

- `conj_torusHom_rootLift`:
  \(\tilde t\,\tilde x_\alpha(u)\,\tilde t^{-1}=\tilde x_\alpha(cu)\).
- `conj_torusHom_weylLift`:
  \(\tilde t\,\tilde n_\alpha(a)\,\tilde t^{-1}=\tilde n_\alpha(ca)\).
- `conj_torusHom_corootSection`:
  \(\tilde t\,s_\alpha(a)\,\tilde t^{-1}=s_\alpha(ca)\,s_\alpha(c)^{-1}\).

All three come from the field `S.conj_steinbergHom`, which says that
conjugation by \(\tilde t\) acts on the image of \(\mathrm{St}\) through
`ambientFullSteinbergTorusAction`, together with the values of the character
action of the full Steinberg group on root generators, Weyl words and torus
words.

`weylLift_one_conj_torusHom`: **the conjugation formula of
Brylinski–Deligne**,
\[
  \tilde n_\alpha(1)\,\tilde t\,\tilde n_\alpha(1)^{-1}
  =\tilde t\,s_\alpha\bigl(\alpha_G(t)^{-1}\bigr).
\]
The proof applies `conj_torusHom_weylLift` to \(e^{-1}\), which gives
\(\tilde t^{-1}\tilde n_\alpha(1)\tilde t=\tilde n_\alpha(c^{-1})\), and then
`corootSection_eq_mul_inv`. By `SteinbergTorusCover.mem_torusHom_range_iff`,
every element of \(E\) over a point of the image of \(T(k)\) in \(G(k)\) has the
form `S.torusHom e`, so the formula applies to every lift \(\tilde t\) of such a
point.

## The statement for every root

`CorootSectionCocycleStatement.{u, v}` is the following proposition. For every
field \(k\) in universe `u`, all data \(p,q,\mathtt{CD},M,Q,\delta\) as above,
every group \(E\) in universe `v` with a cover
`S : SteinbergTorusCover q M δ E`, every root \(\alpha\) of \(C\) and all
\(a,b\in k^\times\),
\[
  s_\alpha(a)\,s_\alpha(b)=s_\alpha(ab)\,\{a,b\}^{Q(\alpha_G^\vee)} .
\]
For simple roots this is `corootSection_mul_simple`: `q.simpleEquiv` is the
restriction of `q.indexEquiv` to the simple roots, so \(\alpha_G^\vee\) is then
the simple coroot `p.rootDatum.coroot (q.simpleEquiv i)`. The statement has no
hypothesis on the field. It is a definition of a proposition, not a theorem:
this module does not prove it for roots that are not simple, and nothing in the
module assumes it.

## Relation to the literature

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
\(\mathbf K_2\)*, Publ. Math. IHÉS 94 (2001), 5–85, registered source
`brylinski-deligne-2001-central-extensions`, SHA-256
`24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`
(PDF page = printed page − 4):

- The Introduction (Notation, printed p. 6, PDF p. 2) defines a central
  extension of an algebraic group \(G\) over \(k\) by \(\mathbf K_2\) as a
  central extension, on the big Zariski site \(\operatorname{Spec}(k)_{Zar}\),
  of the sheaf of groups \(G\) by the sheaf of abelian groups \(\mathbf K_2\),
  the sheaf associated with Quillen's \(K_2\).
- Proposition 3.2 (printed p. 27, PDF p. 23) and the remark after it: a
  central extension of a split unipotent group scheme by \(\mathbf K_2\) is
  trivial and admits a unique trivialization.
- §11.1 (printed pp. 72–74, PDF pp. 68–70) treats \(G=\mathrm{SL}(2)\). It uses
  the trijection of Tits between \(U_+^*\), \(U_-^*\) and \(N_1=N(T)-T\): the
  triples (11.1.1) satisfy (11.1.2), \(n=e_+e_-e_+=e_-e_+e_-\). The section
  \(\tilde n=\tilde e_+\tilde e_-\tilde e_+\) over \(N_1\) is built from the
  unique trivializing sections \(u\mapsto\tilde u\) over \(U_\pm\) given by
  Proposition 3.2 (printed p. 27, PDF p. 23). The section over \(T\) is \(s[n](h)=(hn)^\sim\,\tilde n^{-1}\),
  and Steinberg's cocycle is defined by (11.1.4),
  \(s[n](h_1)s[n](h_2)=s[n](h_1h_2)\,c(h_1,h_2)\). Formula (11.1.5) gives
  \(c(\alpha^\vee(a),\alpha^\vee(b))=Q(\alpha^\vee)\{a,b\}\), in additive
  notation for \(K_2\).
- §11.2 (printed pp. 74–75, PDF pp. 70–71) applies §11.1, for a split simply
  connected group, to the \(\mathrm{SL}(2)\)-subgroup \(S_\alpha\) of each
  root \(\alpha\), with torus \(T_\alpha=\alpha^\vee(\mathbf G_m)\) and
  \(N^1_\alpha=N(T_\alpha)-T_\alpha\).
- Proposition 11.3 (printed p. 75, PDF p. 71) gives, for simply connected
  \(G\), \(n_\alpha\in N_1^\alpha\) and a lift \(\tilde t\) of \(t\in T\),
  formula (11.3.1), \(\operatorname{int}[n_\alpha](\tilde t)=
  \tilde t\,s[n_\alpha](\alpha^\vee(\alpha(t)^{-1}))\).
- Proposition 11.9 (printed p. 77, PDF p. 73) gives the same formula (11.9.1)
  for a split reductive group, with \(n_\alpha\) in the simply connected cover
  of the derived group.

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), 187–275, registered source
`gan-gao-2018-langlands-weissman-program`, SHA-256
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`. The file
is the whole volume; PDF page = printed page + 18:

- §1.2 (printed p. 189, PDF p. 207) describes the objects of Brylinski–Deligne
  as extensions of \(G\) by the sheaf \(\mathbf K_2\) of Quillen's \(K_2\) group
  in the category of sheaves of groups on the big Zariski site of
  \(\operatorname{Spec}(F)\).
- §2.4 (printed pp. 197–198, PDF pp. 215–216) sets
  \(n_\alpha(t)=x_\alpha(t)x_{-\alpha}(-t^{-1})x_\alpha(t)\),
  \(\tilde n_\alpha(t)=\tilde x_\alpha(t)\tilde x_{-\alpha}(-t^{-1})\tilde x_\alpha(t)\)
  and \(s_\alpha(\alpha^\vee(t))=\tilde n_\alpha(t)\tilde n_\alpha(-1)\). It
  restates Proposition 11.3 as (2.3),
  \(\tilde n_\alpha(1)\,\tilde t\,\tilde n_\alpha(1)^{-1}=
  \tilde t\,s_\alpha(\alpha^\vee(\alpha(t)^{-1}))\).
- Proposition 2.5 (printed p. 201, PDF p. 219) identifies, in the
  realization of the torus cover by a bisector \(D\) and a homomorphism
  \(\eta\), the image of the section at a simple root under the map \(q\) from
  the simply connected cover:
  \(q\circ s_\alpha(\alpha^\vee(a))=(\alpha^\vee(a),\{\eta(\alpha^\vee),a\})\),
  with the torus component written first.

The definitions here follow Gan–Gao: `corootSection_eq` is their definition of
\(s_\alpha\). For \(n=n_\alpha(1)\) one has \(\alpha^\vee(a)\,n=n_\alpha(a)\) in
\(\mathrm{SL}(2)\), so Brylinski–Deligne's \(s[n_\alpha(1)](\alpha^\vee(a))\) is
\(\tilde n_\alpha(a)\tilde n_\alpha(1)^{-1}\), which is
`corootSection_eq_mul_inv`. In both sources the central extension is an
extension of sheaves of groups on the big Zariski site of
\(\operatorname{Spec}k\) by the Quillen \(\mathbf K_2\) sheaf, and
\(\tilde x_\alpha\) is the unique splitting, in that category, of its
restriction to the root subgroup \(U_\alpha\), a split unipotent group scheme
(Brylinski–Deligne, Proposition 3.2 and the remark after it, printed p. 27,
PDF p. 23). Here \(E\) is an extension of abstract groups and
\(\tilde x_\alpha(t)\) is the image of the Steinberg generator: by
`rootLift_add` and `rightHom_rootLift` it is a homomorphism from \(k\) to \(E\)
over \(t\mapsto x_\alpha(t)\). The formulas proved in this module are the
corresponding formulas for the images of Steinberg words in this extension of
abstract groups. The module does not compare \(\tilde x_\alpha\) with the
splitting of the sources. In this setting the condition
`steinbergHom_torusWord` of `SteinbergTorusCover` takes the place of Gan–Gao's
Proposition 2.5 at simple roots. `weylLift_one_conj_torusHom` is the formula of
Proposition 11.9 and of (2.3) for \(\tilde n_\alpha(1)\), and
`corootSection_mul_simple` is (11.1.4)–(11.1.5) for simple roots.
`CorootSectionCocycleStatement` is (11.1.4)–(11.1.5) for every root, applied to
the \(\mathrm{SL}(2)\)-subgroup \(S_\alpha\) of §11.2.
