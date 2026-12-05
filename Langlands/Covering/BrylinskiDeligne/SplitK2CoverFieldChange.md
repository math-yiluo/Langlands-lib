# Change of field for the central extensions of split groups by \(K_2\)

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverFieldChange`
describes how the central extensions of `SteinbergTorusCover` behave under a
field extension \(K/k\). It states two results without proving them: the
signed root points of two Chevalley models correspond under scalar extension
up to signs, and a change of field exists between covers over \(k\) and over
\(K\). It defines what such a change of field is and proves three properties
of it. The statement about root points is in the namespace
`Langlands.Covering.BrylinskiDeligne`; the rest is in
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.SteinbergTorusCover`.

## Setting

- \(K/k\) is a field extension (`[Algebra k K]`), with \(k\) and \(K\) in the
  same universe; \(\iota:k\to K\) is `algebraMap k K`.
- `p : SplitPinning G` is a split pinning of a connected reductive group
  \(G\) over \(k\), \(C\xrightarrow{\pi}D\xrightarrow{d}G\) is the simply
  connected cover of the derived group, and
  `q : p.DerivedCoverPinning d π h` is a based pinning of \(C\) on the
  preimage of the pinned torus \(T\), as in
  `Langlands.Covering.BrylinskiDeligne.SplitK2Cover`.
- `pK : p.BaseChange K` is a base change of `p`
  (`Langlands.GroupScheme.Reductive.SplitPinningBaseChange`): a split pinning
  of \(G_K\) whose torus is identified with \(T_K\), with a bijection
  `pK.indexEquiv` of root indices under which roots, coroots and simple-root
  vectors correspond.
- `qK : q.BaseChange K pK`
  (`Langlands.GroupScheme.SimplyConnected.DerivedCoverPinningBaseChange`) is a
  base change of the pinning of \(C\) that is at the same time a derived-cover
  pinning `qK.toDerivedCoverPinning` of \(C_K\) for `pK`. Its root indices
  correspond to those of `q.pinning` through `qK.coverPinning.indexEquiv`.
- `Q : WeylInvariantQuadraticForm p` and `δ : BisectorDatum p Q` are a
  Weyl-invariant quadratic form and a bisector datum \((D,\eta)\).
  `δ.baseChange pK` is the bisector datum \((D_K,\eta_K)\) for
  `Q.baseChange pK`, and `TorusK2Cover.baseChangeTo pK δ` is the
  homomorphism \(E_D\to E_{D_K}\) of the bisector covers of \(T(k)\) and of the
  torus of `pK` over \(K\). It is \(K_2(k)\to K_2(K)\) on the kernels and lies
  over scalar extension of torus points; both constructions are in
  `Langlands.Covering.BrylinskiDeligne.SplitCoverTorusBaseChange`.

## Signed root points under change of field

`pinnedSteinbergRoot p M a t` is the signed root point \(x_a(t)\in G(k)\) of a
Chevalley model `M` of `p`
(`Langlands.Covering.BrylinskiDeligne.ChevalleySteinbergProjection`).
`PinnedSteinbergRootBaseChangeStatement` says the following. Let `D` be
Chevalley Lie data of `p` with a Chevalley model `M` over \(k\), and let `DK`
be Chevalley Lie data of `pK.pinning` with a Chevalley model `MK` over \(K\).
Then there is a sign \(\varepsilon_a\in\mathbb Z^\times\) for each root index
\(a\) of `pK.pinning` with the following three properties.

1. \(\varepsilon_a=1\) for every simple root \(a\), that is, for every \(a\)
   in `pK.pinning.base.support`.
2. \(\varepsilon_{-a}=\varepsilon_a\) for every root index \(a\), where the
   index of \(-a\) is `pK.pinning.rootDatum.reflectionPerm a a`, the image of
   \(a\) under its own reflection.
3. For all \(t\in k\),
   \[
     \texttt{rationalExtend}\;k\;K\;G\,\bigl(x_{\mathrm{indexEquiv}(a)}(t)\bigr)
     = x'_a\bigl(\varepsilon_a\,\iota(t)\bigr),
   \]
   where \(x'\) are the signed root points of `MK` and
   `rationalExtend k K G` is scalar extension \(G(k)\to G(K)\) of rational
   points.

The data `D` and `DK` are arbitrary, so the two families of signed root
points need not be related by more than a sign. In characteristic \(2\) the
sign has no effect on the points, and the conditions only fix the choice of
\(\varepsilon\).

Mathematical origin: the base change of the root parametrization
\(t\mapsto x_a(t)\) is an isomorphism of \(\mathbb G_a\) onto the root group
of the corresponding root of \(G_K\), equivariant for the torus. Such
isomorphisms differ by a scalar, so the claim is that the scalar is \(\pm1\).
A Chevalley basis is unique up to sign changes and automorphisms (Steinberg,
Chapter 1, Theorem 1 and Remark (a)), and the root points of a Chevalley model
are the exponentials of a Chevalley basis. The two normalizations of the
signs have the following origin.

- Simple roots. On a simple root the signed root point of a Chevalley model is
  the point of the normalized root map of the pinning
  (`pinnedSteinbergRoot_simple` in
  `Langlands.Covering.BrylinskiDeligne.ChevalleySteinbergProjection`), and the
  base change `pK` matches the simple-root vectors of `p` and of `pK.pinning`.
  So no sign is needed there, and the statement asks for \(\varepsilon_a=1\).
- Opposite roots. The vectors \(X_a\) and \(X_{-a}\) of a Chevalley basis
  have bracket the coroot \(H_a\), so a sign change of \(X_a\) comes with
  the same sign change of \(X_{-a}\). In the group, the root points at
  \(a\) and \(-a\) together form a homomorphism from \(\mathrm{SL}_2\)
  whose diagonal torus maps by the coroot; rescaling \(x_a\) by \(c\)
  forces \(x_{-a}\) to be rescaled by \(c^{-1}\), and \(c^{-1}=c\) for
  \(c=\pm1\).

A change of field of the covers uses both normalizations. With equal signs
on \(a\) and \(-a\), the element
\(w_a(t)=x_a(t)x_{-a}(-t^{-1})x_a(t)\) goes to
\(w_{a'}(\varepsilon_a\iota(t))\), so the relation (B′)
\(w_a(t)x_a(u)w_a(-t)=x_{-a}(-t^{-2}u)\) of the Steinberg group (Steinberg,
Chapter 6, opening) is respected. With \(\varepsilon_a=1\) on a simple root
\(a\), the torus word \(h_a(x)=w_a(x)w_a(-1)\) goes to the torus word
\(h_{a'}(\iota(x))\). A sign \(-1\) would instead give
\(h_{a'}(-\iota(x))h_{a'}(-1)^{-1}=c(\iota(x),-1)^{-1}h_{a'}(\iota(x))\),
where \(c(s,t)=h_{a'}(s)h_{a'}(t)h_{a'}(st)^{-1}\) is the Steinberg symbol;
it need not be trivial in the Steinberg group.

## The structure of a change of field

For covers `S : SteinbergTorusCover q M δ E` over \(k\) and
`SK : SteinbergTorusCover qK.toDerivedCoverPinning MK (δ.baseChange pK) EK`
over \(K\), for any Chevalley model `MK` of the pinning of `qK`,
`S.FieldChange SK` consists of the following.

- `toHom : E →* EK` and a sign `sign a : ℤˣ` for each root index \(a\) of
  `q.pinning`.
- `rightHom_toHom`: `toHom` lies over scalar extension
  \(G(k)\to G(K)\).
- `toHom_torusHom`: on the image of the bisector cover \(E_D\), `toHom` is
  `TorusK2Cover.baseChangeTo pK δ` followed by `SK.torusHom`.
- `toHom_steinbergHom_rootGenerator`: `toHom` sends the image under
  `S.steinbergHom` of the root generator \(x_a(t)\) to the image under
  `SK.steinbergHom` of the root generator \(x_{a'}(\varepsilon_a\iota(t))\),
  where \(a'\) is `qK.coverPinning.indexEquiv.symm a` and
  \(\varepsilon_a\) is `sign a`.

Proved properties, for `F : S.FieldChange SK`:

- `toHom_inl`: on the kernels, `F.toHom` is
  `MilnorK2.map (algebraMap k K)`, \(K_2(k)\to K_2(K)\). Proof: the image of
  \(b\in K_2(k)\) in \(E\) is the image of \(b\) under `S.torusHom`
  (`torusHom_inl`); apply `toHom_torusHom`, then `baseChangeTo_inl`, then
  `torusHom_inl` for `SK`.
- `toHom_steinbergHom_torusWord`: for a simple root \(\alpha'\) of the pinning
  of `qK` with corresponding simple root \(\alpha\) of `q.pinning`
  (`qK.coverPinning.simpleEquiv`) and \(x\in k^\times\), `F.toHom` sends the
  image of the torus word \(h_\alpha(x)\) to the image of \(h_{\alpha'}(\iota x)\).
  No sign enters. Proof: by `steinbergHom_torusWord` both sides are images
  of coroot lifts \((\{\eta(\alpha^\vee),x\},\alpha^\vee(x))\). The simple
  roots of `p` and `pK` attached to \(\alpha\) and \(\alpha'\) correspond
  under `pK.simpleEquiv`. Then `toHom_torusHom` and
  `BisectorDatum.baseChangeTo_torusCorootLift` conclude.
- `toHom_eq_of_sign_eq`: two changes of field with the same signs have the
  same `toHom`. Proof: by `FullSteinbergGroup.hom_ext` they agree after
  `S.steinbergHom`. They agree after `S.torusHom` by `toHom_torusHom`, and
  every element of \(E\) is such a product (`generated`).

## Existence

`FieldChangeExistsStatement` says: if \(k\) satisfies `SteinbergFieldCondition q`,
then `S.FieldChange SK` is nonempty for all covers `S` and `SK` in the setting
above. The universe parameters are `u` for the fields, `v` for \(E\) and `w`
for \(E_K\). The condition is imposed on \(k\) only.

Mathematical origin. Brylinski and Deligne define central extensions of
\(G\) by the sheaf \(\mathbf K_2\): extensions of sheaves of groups on the
big Zariski site of \(\operatorname{Spec}k\). Such an extension gives a
central extension of \(G(k)\) by \(K_2(k)\), and they determine the
functoriality of their classification in \(G\) and in \(k\)
(Introduction, printed p. 6). Restricting sections from
\(\operatorname{Spec}k\) to \(\operatorname{Spec}K\) gives a homomorphism
of the extension over \(k\) to the one over \(K\), compatible with
\(K_2(k)\to K_2(K)\) and \(G(k)\to G(K)\); `FieldChange` axiomatizes such a
homomorphism for the covers of `SteinbergTorusCover`. In the explicit
description of Gan and Gao (§2.4–§2.6), the torus part of the cover is the
cover of a bisector datum \((D,\eta)\), and its change of field is the base
change \((D_K,\eta_K)\) of the datum. The root elements have canonical lifts
\(\tilde x_\alpha(t)\) (Gan–Gao §2.4), which come from the unique
trivializing section of the extension over a root subgroup
(Brylinski–Deligne §11.1, by Proposition 3.2). Under scalar extension the
canonical lift of \(x_a(t)\) goes to the canonical lift of its image
\(x_{a'}(\varepsilon_a\iota(t))\); that is the field
`toHom_steinbergHom_rootGenerator`.

The hypothesis is Steinberg's condition on \(k\), which is the hypothesis of
`PinnedFullSteinbergUniversalStatement` in
`Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergStatements`: the full
Steinberg group \(\mathrm{St}(k)\) is then a universal central extension
of \(C(k)\) (Steinberg, Chapter 7, Theorem 10). This suggests the following
route to a change of field; the module does not carry it out.

1. By the lifting property of universal central extensions (Steinberg,
   Chapter 7, (ix), printed p. 49), the composite \(C(k)\to G(k)\to G(K)\)
   lifts uniquely to a homomorphism \(f:\mathrm{St}(k)\to E_K\) into the
   cover over \(K\).
2. \(f\) sends the root generator \(x_a(t)\) to the image of
   \(x_{a'}(\varepsilon_a\iota(t))\), where the signs are those that
   `PinnedSteinbergRootBaseChangeStatement` gives for the pinning of \(C\)
   and its base change `qK.coverPinning`. Both elements lie over the same
   point of \(G(K)\). Choosing \(s\in k^\times\) with
   \(c=s^2-1\neq0\), the root generator \(x_a(ct)\) is the commutator of
   the torus word \(h_a(s)\) with \(x_a(t)\), and likewise over \(K\). A
   commutator in a central extension depends only on the images of its
   entries, which is the argument of steps (2)–(3) of the proof of Theorem 10
   (printed p. 50); the signs being equal on opposite roots, \(h_a(s)\) and
   \(h_{a'}(\iota(s))\) have the same image in \(G(K)\).
3. On the image of the bisector cover one takes
   `TorusK2Cover.baseChangeTo pK δ`. Every element of \(E\) is a product of
   images of \(\mathrm{St}(k)\) and of the bisector cover (`generated`), so
   these two prescriptions determine `toHom`. To obtain it one has to check
   that they are compatible: they must agree on the elements of \(E\) that
   lie in both images, and respect the conjugation of the image of
   \(\mathrm{St}(k)\) by the image of the bisector cover
   (`conj_steinbergHom`).

Over a field failing Steinberg's condition, which is finite
(`finite_of_not_steinbergFieldCondition`), \(K_2(k)\) is trivial
(`MilnorK2.eq_one_of_finite` in `Langlands.KTheory.MilnorK2Finite`), so
\(E\to G(k)\) is an isomorphism; `FieldChangeExistsStatement` says nothing
about these fields.

## Sources

- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
  \(K_2\)*, Publ. Math. IHÉS 94 (2001), Introduction, printed p. 6 (PDF
  p. 2): central extensions of \(G(k)\) by \(K_2(k)\) functorial in \(k\),
  and the functoriality of the classification in \(G\) and \(k\);
  Proposition 3.2, printed p. 27 (PDF p. 23): a central extension of a split
  unipotent group by \(\mathbf K_2\) has a unique trivialization; §11.1,
  printed pp. 72–73 (PDF pp. 68–69): the trivializing sections over the root
  subgroups of \(\mathrm{SL}(2)\).
  `brylinski-deligne-2001-central-extensions`, SHA-256
  `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`.
- W. T. Gan and F. Gao, *The Langlands–Weissman program for
  Brylinski–Deligne extensions*, Astérisque 398 (2018), §2.4 (printed
  pp. 197–198, the canonical lifts and the sections \(s_\alpha\)), §2.5
  (printed pp. 198–199, the coroot lattice \(Y_{sc}\) and the map \(q\)) and
  §2.6 (printed pp. 200–202, the bisector datum \((D,\eta)\), the cover of the
  torus and Proposition 2.5 on printed p. 201); PDF pp. 215–220 of the
  retained file, which is the whole volume.
  `gan-gao-2018-langlands-weissman-program`, SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
- R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture
  Series 66 (2016), Chapter 1, Theorem 1 and Remark (a), printed p. 7 (PDF
  p. 20): a Chevalley basis is unique up to sign changes and automorphisms;
  Chapter 6, opening, printed p. 43 (PDF p. 56): the relations (A), (B),
  (B′) and (C), with \(w_\alpha(t)\) and \(h_\alpha(t)\); Chapter 7, (ix),
  printed p. 49 (PDF p. 62): the lifting property of a universal central
  extension along a homomorphism to a group with a central extension;
  Chapter 7, Theorem 10, printed p. 49 (PDF p. 62), with its proof on
  printed p. 50 (PDF p. 63): universality of the Steinberg group, and the
  lifting of root elements as commutators in a central extension.
  `steinberg-2016-lectures-chevalley-groups`, SHA-256
  `e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
