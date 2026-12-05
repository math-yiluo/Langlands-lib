# Uniqueness of the central extension of a split reductive group by \(K_2\)

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverUniquenessStatement`
states that the generators and relations of `SteinbergTorusCover` (module
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`) determine the cover up to a
unique isomorphism. It proves the uniqueness of the isomorphism and two of its
properties, and states its existence as the proposition
`SteinbergTorusCoverUniqueStatement` without proving it. All declarations are
in the namespace `Langlands.Covering.BrylinskiDeligne.SplitK2Cover`.

## Setting

The setting is that of `SteinbergTorusCover`.

- \(k\) is a field, with no restriction on its size or characteristic.
- `p : SplitPinning G` is a split pinning of a connected reductive group
  \(G\) over \(\operatorname{Spec}k\), with pinned maximal torus \(T\).
- \(C\xrightarrow{\pi}D\xrightarrow{d}G\) is the simply connected cover of the
  derived group followed by its inclusion, and
  `q : p.DerivedCoverPinning d π h` is a compatible based pinning of \(C\).
- `M` is a Chevalley model of `q.pinning` over \(k\) for Chevalley Lie data
  `CD`, and \(\mathrm{St}\) is the full Steinberg group
  `FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)`.
- `Q : WeylInvariantQuadraticForm p` is a Weyl-invariant integral quadratic
  form on the cocharacters of \(T\), `δ : BisectorDatum p Q` is a bisector
  datum \((D,\eta)\) of \(Q\), and \(E_D\) is the bisector cover
  `TorusK2Cover.Extension p.isSplitTorus δ.bisector` of \(T(k)\).

A cover `S : SteinbergTorusCover q M δ E` is an extension `S.extension` of
\(G(k)\) by \(K_2(k)\) with middle group \(E\) and central kernel
(`S.central`), with homomorphisms `S.steinbergHom : St →* E` over
\(\mathrm{St}\to C(k)\to G(k)\) (`S.rightHom_steinbergHom`) and `S.torusHom`
from \(E_D\) over \(T(k)\to G(k)\) (`S.rightHom_torusHom`) that is the
inclusion on \(K_2(k)\) (`S.torusHom_inl`). They are subject to two
relations: the torus word \(h_\alpha(a)\) of a simple root \(\alpha\) goes to
the element \((\{\eta(\alpha^\vee),a\},\alpha^\vee(a))\) of \(E_D\)
(`S.steinbergHom_torusWord`, with \(\alpha^\vee\) the matched simple coroot
of \(G\)), and conjugation by the image of \(e\in E_D\) acts on the image of
\(\mathrm{St}\) through the action of the image of \(e\) in \(T(k)\)
(`S.conj_steinbergHom`). Finally, every element of \(E\) is the image of an
element of \(\mathrm{St}\) times the image of an element of \(E_D\)
(`S.generated`).

## Proved results

Let \(S\) and \(S'\) be covers for the same `q`, `M` and `δ`, with middle groups
\(E\) (in `Type v`) and \(E'\) (in `Type w`).

- `SteinbergTorusCover.hom_ext`: two homomorphisms \(f_1,f_2:E\to E'\) that
  agree on `S.steinbergHom g` for every \(g\in\mathrm{St}\) and on
  `S.torusHom e` for every \(e\in E_D\) are equal. Every \(x\in E\) is
  `S.steinbergHom g * S.torusHom e` by `S.generated`.
- `SteinbergTorusCover.rightHom_apply_of_compat`: if \(f:E\to E'\) sends
  `S.steinbergHom g` to `S'.steinbergHom g` and `S.torusHom e` to
  `S'.torusHom e`, then `S'.extension.rightHom (f x) = S.extension.rightHom x`
  for every \(x\in E\). Write \(x\) as above; both sides are the product of the
  images in \(G(k)\) of \(g\) and \(e\) (`rightHom_steinbergHom`,
  `rightHom_torusHom` for both covers).
- `SteinbergTorusCover.apply_inl_of_compat`: if \(f\) sends `S.torusHom e` to
  `S'.torusHom e`, then \(f\) sends `S.extension.inl b` to
  `S'.extension.inl b` for every \(b\in K_2(k)\), by `torusHom_inl` for both
  covers.

## The statement

`SteinbergTorusCoverUniqueStatement` (universe parameters `u` for the field
and `v`, `w` for the two middle groups) says: for every field \(k\) and all
data as above, and any two covers `S : SteinbergTorusCover q M δ E` and
`S' : SteinbergTorusCover q M δ E'`, there is a group isomorphism
`f : E ≃* E'` with `f (S.steinbergHom g) = S'.steinbergHom g` for every
\(g\in\mathrm{St}\) and `f (S.torusHom e) = S'.torusHom e` for every
\(e\in E_D\).

By `hom_ext` such an isomorphism is unique, and by the two other results it lies
over \(G(k)\) and is the identity on \(K_2(k)\): it is an equivalence of
extensions. So the statement says that `SteinbergTorusCover q M δ` presents its
middle group by generators (the images of \(\mathrm{St}\) and \(E_D\)) and
relations. The theorem `exists_steinbergTorusCover` of the module
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover` constructs a cover over
every field, with middle group in the universe of the field, from the
presentation, universality and kernel-symbol statements for the full pinned
Steinberg group (`PinnedFullSteinbergPresentationStatement`,
`PinnedFullSteinbergUniversalStatement`,
`PinnedFullSteinbergKernelSymbolStatement`) and the equivariance proposition
`SplitPinning.DerivedCoverRootEquivarianceStatement`. Together with
`SteinbergTorusCoverUniqueStatement` it would give, under these four
propositions, a cover over every field that is unique up to unique
isomorphism.

There is no hypothesis on the field. Over a finite field outside Steinberg's
universality condition \(K_2(k)\) is trivial (Milnor, Corollary 9.13), so both
covers map isomorphically to \(G(k)\).

## Mathematical origin

Brylinski and Deligne attach to a central extension of \(G\) by the sheaf
\(K_2\) (a multiplicative \(K_2\)-torsor) a triple \((Q,\mathcal E,\varphi)\)
and prove that this gives an equivalence of categories between such
extensions and such triples (Theorem 7.2, printed p. 55, PDF p. 51). For a
split simply connected group they characterize the extension \(\mathcal E\) of
the cocharacter lattice by \(k^\times\) up to unique isomorphism by
generators, the lifts of the coroots, and relations (Proposition 11.7,
printed p. 76, PDF p. 72). Proposition 11.3 (printed p. 75, PDF p. 71) and its
analogue 11.9 for a split reductive group (printed p. 77, PDF p. 73) give the
conjugation action of the elements \(n_\alpha\) on lifts of torus elements,
and 11.10–11.12 (printed pp. 77–78, PDF pp. 73–74) the resulting action of the
normalizer of the torus. Gan and Gao, following Brylinski–Deligne §11,
rigidify the extension of the cocharacter lattice for a simply connected group
by the elements \(s_Q(\alpha^\vee)\) and note that "any two choices are
isomorphic by a unique isomorphism"; for a general split reductive group they
build the extension from the simply connected cover and the torus (Gan–Gao,
§2.4–§2.5, printed pp. 197–199, PDF pp. 215–217). The statement here is the
analogue at the level of groups of rational points for the explicit
presentation of `SteinbergTorusCover`; it is not quoted from these sources.

The comparison with the classification of Brylinski–Deligne (Theorem 7.2) is
not stated: this module does not state that a cover in the sense of
`SteinbergTorusCover` is the group of \(k\)-points of the central extension of
\(G\) by \(K_2\) attached to a triple \((Q,\mathcal E,\varphi)\), nor any other
relation between the two.

A proof is expected along these lines. Define \(f\) on
`S.steinbergHom g * S.torusHom e` as `S'.steinbergHom g * S'.torusHom e`. It is
well defined if `S.steinbergHom g = S.torusHom e` implies
`S'.steinbergHom g = S'.torusHom e`, and it is then a homomorphism by the
conjugation relation. If the images agree, the image of \(g\) in \(C(k)\) lies
in the preimage of the torus, which is spanned by the simple coroot points, so
\(g\) is a product of simple torus words (whose images are fixed by the first
relation for both covers) and an element of the kernel of
\(\mathrm{St}\to C(k)\). That kernel is the normal subgroup generated by the
torus defects \(h_\beta(a)h_\beta(b)h_\beta(ab)^{-1}\) (Steinberg's
presentation), and its image is the same for both covers when
every torus defect is a product of torus defects of simple roots, as in
Matsumoto's description of the kernel. These are the inputs; the statement does
not assume them.

## Sources

- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
  \(K_2\)*, Publ. Math. IHÉS 94 (2001), Theorem 7.2, printed p. 55 (PDF
  p. 51); §11, Proposition 11.3, printed p. 75 (PDF p. 71), Proposition 11.7,
  printed p. 76 (PDF p. 72), and 11.8–11.12, printed pp. 76–78 (PDF
  pp. 72–74); registered as `brylinski-deligne-2001-central-extensions`.
- W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), §2.4 (rigidification and uniqueness of
  the choice, printed p. 198, PDF p. 216) and §2.5 (printed pp. 198–199, PDF
  pp. 216–217); registered as `gan-gao-2018-langlands-weissman-program`.
- R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series
  66 (2016), Chapter 6, Theorem 8, printed p. 43 (PDF p. 56), and Chapter 7,
  Theorem 10, printed pp. 49–51 (PDF pp. 62–64); registered as
  `steinberg-2016-lectures-chevalley-groups`.
- H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
  déployés*, Ann. Sci. ENS (4) 2 (1969), Theorem 5.10, printed p. 30 (PDF
  p. 31); registered as `matsumoto-1969-sous-groupes-arithmetiques`.
- J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
  Studies 72 (1971), Corollary 9.13, printed p. 78 (PDF p. 82); registered as
  `milnor-1971-introduction-algebraic-k-theory`.
