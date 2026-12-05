# Uniqueness of the central extension of a split reductive group by \(K_2\): the proof

## Result

The theorem
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.steinbergTorusCoverUnique`
proves `SteinbergTorusCoverUniqueStatement.{u, v, w}` (module
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverUniquenessStatement`) at
arbitrary universe levels, with no further hypothesis. For every field \(k\),
every split pinning `p` of a connected reductive group \(G\) over
\(\operatorname{Spec}k\) with simply connected derived cover
\(C\xrightarrow{\pi}D\xrightarrow{d}G\) and compatible based pinning `q`,
every Chevalley model `M`, Weyl-invariant quadratic form `Q` and bisector
datum `δ`, any two covers `S : SteinbergTorusCover q M δ E` and
`S' : SteinbergTorusCover q M δ E'` are isomorphic by a group isomorphism
\(f:E\simeq E'\) with \(f(s\,g)=s'g\) for every \(g\) in the full Steinberg
group \(\mathrm{St}\) and \(f(t\,e)=t'e\) for every \(e\) in the bisector cover
\(E_D\) of \(T(k)\). Here and below \(s,s'\) are `S.steinbergHom`,
`S'.steinbergHom` and \(t,t'\) are `S.torusHom`, `S'.torusHom`.

The isomorphism is `SteinbergTorusCover.liftEquiv S S' hP`, which sends
\(s\,g\cdot t\,e\) to \(s'g\cdot t'e\). The theorem
`steinbergTorusCoverUnique_of_presentation` derives the statement from
Steinberg's presentation of the full pinned Steinberg group,
`PinnedFullSteinbergPresentationStatement.{u}` (module
`Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergStatements`), and
`steinbergTorusCoverUnique` applies it to the theorem
`pinnedFullSteinbergPresentation` of the module
[PinnedFullSteinbergPresentationProof](PinnedFullSteinbergPresentationProof.md).
The field may be finite or infinite, of any characteristic.

## Proof

The declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.SteinbergTorusCover`, except
the two final theorems. Write \(x_\alpha(u)\), \(w_\alpha(a)\), \(h_\alpha(a)\)
for the root generators, Weyl words and torus words of \(\mathrm{St}\), and
\(\rho:\mathrm{St}\to C(k)\) for `pinnedFullSteinbergProjection q.pinning M`.

**Relations in \(\mathrm{St}\).** `rootGenerator_add` is relation (A),
`weylWord_neg` gives \(w_\alpha(-a)=w_\alpha(a)^{-1}\), so
\(h_\alpha(a)=w_\alpha(a)w_\alpha(1)^{-1}\) (`torusWord_eq`), and
`torusWord_negIndex` gives \(h_{-\alpha}(a)=h_\alpha(a)^{-1}\) from the
rank-one relation (B′). The torus \(T(k)\) acts on \(w_\alpha(a)\) by
\(w_\alpha(\alpha(\tau)a)\), with \(\alpha\) read as the matched root of \(G\)
(`ambientFullSteinbergTorusAction_weylWord`).

**One cover.** In a cover \(S\), the image of \(K_2(k)\) is central
(`inl_comm`), every element of \(\ker\rho\) maps into it
(`exists_inl_of_projection_eq_one`), and \(t\) is injective
(`torusHom_injective`), because \(T(k)\to G(k)\) and \(K_2(k)\to E\) are. For a
simple root \(\beta\), conjugation by \(s(w_\beta(1))\) preserves the image of
\(E_D\) (`weylWord_conj_torusHom`):
\[
s(w_\beta(1))\,t(e)\,s(w_\beta(1))^{-1}=t\bigl(e\cdot\tilde e_\beta(\beta(\tau)^{-1})\bigr),
\]
where \(\tau\) is the image of \(e\) in \(T(k)\) and \(\tilde e_\beta\) is
`δ.torusCorootLift` of the matched simple coroot. This follows from the
conjugation relation `S.conj_steinbergHom` applied to \(e^{-1}\) and the
torus-word relation `S.steinbergHom_torusWord` at
\(h_\beta(\beta(\tau)^{-1})\).

**A scaling lemma.** `eq_of_central_ratio_of_scale`: let \(A,B:k\to H\) be
additive maps into a group with central ratio \(A(u)B(u)^{-1}\). If the ratio is
unchanged under \(u\mapsto lu\) for some \(l\neq1\), then \(A=B\). The ratio is
additive in \(u\), so it vanishes on \((l-1)u\), which runs over all of \(k\).

**Two subgroups of \(\mathrm{St}\).** For two covers \(S,S'\),
`torusAgreement S S'` (written \(W\)) consists of the \(g\) with
\(s\,g=t\,e\) and \(s'g=t'e\) for one \(e\in E_D\), and
`kernelAgreement S S'` (written \(K\)) of the \(g\) with
\(s\,g\) and \(s'g\) the images of one \(b\in K_2(k)\). \(K\) is normal
(`kernelAgreement_normal`) and \(K\le W\) (`kernelAgreement_le`). By
`weylWord_conj_torusHom` in both covers, \(W\) is stable under conjugation by
\(w_\beta(1)\) for simple \(\beta\) (`conj_mem_torusAgreement`). The torus words
of simple roots lie in \(W\) by the defining relation of both covers
(`torusWord_simple_mem`). An element of \(W\cap\ker\rho\) lies in \(K\)
(`mem_kernelAgreement`): its \(e\) maps to \(1\) in \(T(k)\), so it comes from
\(K_2(k)\).

**Simple Weyl conjugation in a cover.** Let \(\beta\) be simple and
\(\gamma\neq\pm\beta\) a root, and let \(c\) be the unit
`SteinbergRootGroup.weylScale CD β 1 γ` of the Chevalley model.

- In \(C(k)\): `steinbergPoint_simple_conj` transports
  `SteinbergRootGroup.matrixProjection_simple_conj` for the root group
  `SteinbergRootGroup.chevRootGroup CD M` through the injective matrix map
  `HigherRankSteinberg.pointMatrix_injective`. Hence
  \(\rho(w_\beta(1)x_\gamma(u)w_\beta(1)^{-1})=\rho(x_{s_\beta\gamma}(cu))\)
  (`projection_simple_conj`).
- `steinbergHom_simple_conj`: in a cover, the ratio of the images of
  \(w_\beta(1)x_\gamma(u)w_\beta(1)^{-1}\) and \(x_{s_\beta\gamma}(cu)\) is the
  image of some \(b\in K_2(k)\), so it is central. Over a finite field
  \(K_2(k)=1\) (`MilnorK2.eq_one_of_finite`) and the ratio is trivial. Over an
  infinite field, `exists_torus_scale` gives a point \(\sigma\) of the torus of
  \(C\) with \(\beta(\sigma)=1\neq\gamma(\sigma)\) and
  \((s_\beta\gamma)(\sigma)=\gamma(\sigma)\). Take the cocharacter
  \(\nu=2\gamma^\vee-\langle\beta,\gamma^\vee\rangle\beta^\vee\). It pairs to
  \(0\) with \(\beta\) and to \(4-\langle\gamma,\beta^\vee\rangle\langle\beta,\gamma^\vee\rangle\)
  with \(\gamma\). That number is nonzero because \(\gamma\) and \(\beta\) are
  linearly independent in the reduced root system
  (`RootPairing.linearIndependent_iff_coxeterWeight_ne_four`). Put
  \(\sigma=\nu(y)\) for a \(y\in k^\times\) that is not a root of unity of
  that order. Lift the image of \(\sigma\) in \(T(k)\) to \(e\in E_D\).
  Conjugation by \(t(e)\) fixes the central ratio. By `S.conj_steinbergHom`
  and `charEval_ambientRoot_map` it acts on \(\mathrm{St}\) by
  \(w_\beta(1)\mapsto w_\beta(1)\), \(x_\gamma(u)\mapsto x_\gamma(\gamma(\sigma)u)\)
  and \(x_{s_\beta\gamma}(cu)\mapsto x_{s_\beta\gamma}(c\gamma(\sigma)u)\). So
  the ratio at \(u\) equals the ratio at \(\gamma(\sigma)u\), and the scaling
  lemma with \(l=\gamma(\sigma)\) gives equality.
- Writing \(w_\gamma(a)=x_\gamma(a)x_{-\gamma}(-a^{-1})x_\gamma(a)\) and using
  `HigherRankSteinberg.reflect_opp` and `SteinbergRootGroup.weylScale_opp`
  (the scalar for \(-\gamma\) is \(c^{-1}\)):
  \(w_\beta(1)w_\gamma(a)w_\beta(1)^{-1}\) and \(w_{s_\beta\gamma}(ca)\) have
  the same image (`steinbergHom_simple_conj_weylWord`). Likewise
  \(w_\beta(1)h_\gamma(a)w_\beta(1)^{-1}\) and
  \(h_{s_\beta\gamma}(ca)h_{s_\beta\gamma}(c)^{-1}\) have the same image
  (`steinbergHom_simple_conj_torusWord`).

**All torus words lie in \(W\).** `torusWord_mem_reflect`: if all
\(h_\gamma(a)\) lie in \(W\), then by `conj_mem_torusAgreement` and the previous
step in both covers all \(h_{s_\beta\gamma}(ca)h_{s_\beta\gamma}(c)^{-1}\) lie
in \(W\). At \(a=c^{-1}\) this gives \(h_{s_\beta\gamma}(c)\in W\), since
\(h(1)=1\), and then every \(h_{s_\beta\gamma}(b)\in W\). `torusWord_mem`
proves \(h_\alpha(a)\in W\) for every root \(\alpha\) by Mathlib's induction
`RootPairing.Base.induction_reflect`: every root is a simple root, the negative
of one, or a simple reflection of a root. Negatives use `torusWord_negIndex`,
and the reflections of \(\pm\beta\) by \(s_\beta\) are \(\mp\beta\).

**The kernel lies in \(W\).** `ker_le_torusAgreement`: \(C\) is simply
connected, so the injectivity part of the presentation statement and
`ker_pinnedFullSteinbergProjection_of_injective` identify \(\ker\rho\) with the
normal closure of the torus defects \(h_\alpha(c)h_\alpha(d)h_\alpha(cd)^{-1}\)
for all roots \(\alpha\). Each defect lies in \(W\) by the previous step and in
\(\ker\rho\) (`pinnedFullSteinbergProjection_torusDefect`), hence in the normal
subgroup \(K\le W\).

**The preimage torus.** Let \(T_{sc}\) be the preimage torus of the cover
choice, with points mapped to \(C(k)\) by
`SplitCoverCorootComparison.scInclusion`.

- Its group of points is identified with the functions from the simple roots
  to \(k^\times\) (`SplitCoverCorootComparison.coordinates`). The basis points
  are the simple-coroot points `scCoroot` (`coordinates_symm_mulSingle`), and
  these are the projections of the simple torus words
  (`projection_torusWord_simple`). So every point of \(T_{sc}(k)\) maps to
  \(\rho(W)\) (`scInclusion_mem_map`).
- If \(c\in C(k)\) and \(\tau\in T(k)\) have the same image in \(G(k)\), then
  \(c\) comes from \(T_{sc}(k)\) (`exists_scInclusion_eq`), because \(T_{sc}\)
  is the pullback of \(C\to G\) and \(T\to G\)
  (`subgroupIntersection_isPullback`).

**Agreement.** If \(s\,g=t\,e\), then \(\rho(g)\) and the image of \(e\) in
\(T(k)\) have the same image in \(G(k)\) (`S.rightHom_steinbergHom`,
`S.rightHom_torusHom`). So \(\rho(g)=\rho(w)\) for some \(w\in W\). Then
\(gw^{-1}\in\ker\rho\le W\), so \(g\in W\)
(`mem_torusAgreement_of_steinbergHom_eq`). Thus \(s\,g=t\,e'\) and
\(s'g=t'e'\) for some \(e'\). Injectivity of \(t\) gives \(e'=e\), so
\(s'g=t'e\) (`steinbergHom_eq_torusHom`).

**The isomorphism.** If \(s\,g_1\cdot t\,e_1=s\,g_2\cdot t\,e_2\), then
\(s(g_2^{-1}g_1)=t(e_2e_1^{-1})\), and agreement gives the same equation in
\(S'\) (`agree`). So `liftFun S S'`, defined on a decomposition chosen by
`S.generated`, satisfies \(s\,g\cdot t\,e\mapsto s'g\cdot t'e\) for every
decomposition (`liftFun_spec`). It is multiplicative by `mul_decomp`, which
follows from the conjugation relation:
\[
s\,g_1\,t\,e_1\cdot s\,g_2\,t\,e_2=s\bigl(g_1\cdot\tau_1(g_2)\bigr)\,t(e_1e_2),
\]
with \(\tau_1\) the action of the image of \(e_1\) in \(T(k)\). Hence it is a
homomorphism (`liftHom`), and `liftHom S' S` is its inverse
(`liftHom_liftHom`). This gives `liftEquiv`, with `liftEquiv_steinbergHom` and
`liftEquiv_torusHom`.

## Relation to the source

Brylinski and Deligne characterize, for a split simply connected group, the
extension \(\mathcal E\) of the cocharacter lattice by \(k^\times\) up to unique
isomorphism by generators and relations (Proposition 11.7). Gan and Gao
(§2.4–§2.5) rigidify it by the lifts of the coroots, note that any two choices
are isomorphic by a unique isomorphism, and build the general split case from
the simply connected cover and the torus. The statement proved here is the
analogue for the groups of rational points with the explicit presentation of
`SteinbergTorusCover`; it is not quoted from these sources, and the proof is
not theirs.

- The formula of `weylWord_conj_torusHom` is the analogue in a cover of
  Brylinski–Deligne, Proposition 11.3:
  \(\operatorname{int}[n_\alpha](\tilde t)=\tilde t\cdot s[n_\alpha](\alpha^\vee(\alpha(t)^{-1}))\).
  Gan–Gao restate it as their formula (2.3).
- `steinbergPoint_simple_conj` is Steinberg's Lemma 20(b) in the Chevalley
  model, \(w_\alpha(1)x_\beta(t)w_\alpha(1)^{-1}=x_{w_\alpha\beta}(ct)\).
- Steinberg's Lemma 37(a)–(c) derives these relations from (A) and (B) (from
  (A) and (B′) in rank one), for \(\alpha\neq\pm\beta\) through his
  Lemma 36. The proof here
  does not prove it in \(\mathrm{St}\). It proves it in each cover by the
  argument above: a central discrepancy that is trivial over a finite field and
  invariant under a torus scaling over an infinite field.
- The induction over simple reflections in `torusWord_mem` follows the proof
  of Steinberg's Lemma 38(b).
- The Markdown of the statement module sketches a different route for the
  kernel, through Matsumoto's description of the torus defects as products of
  torus defects of simple roots. The proof here does not use it: it places the
  torus words of all roots in \(W\) directly.
- \(K_2\) of a finite field is trivial by Milnor, Corollary 9.13.

## Sources

- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
  \(K_2\)*, Publ. Math. IHÉS 94 (2001), §11, Proposition 11.3, printed p. 75
  (PDF p. 71), and Proposition 11.7, printed p. 76 (PDF p. 72); registered as
  `brylinski-deligne-2001-central-extensions`.
- W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), §2.4–§2.5, formula (2.3), printed
  pp. 198–199 (PDF pp. 216–217); registered as
  `gan-gao-2018-langlands-weissman-program`.
- R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series
  66 (2016); PDF page = printed page plus 13. Chapter 3, Lemma 20(b), printed
  p. 23 (PDF p. 36); Chapter 6, Theorem 8, printed p. 43 (PDF p. 56), and
  Lemmas 37–38, printed pp. 44–45 (PDF pp. 57–58); registered as
  `steinberg-2016-lectures-chevalley-groups`.
- J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
  Studies 72 (1971), Corollary 9.13, printed p. 78 (PDF p. 82); registered as
  `milnor-1971-introduction-algebraic-k-theory`.
