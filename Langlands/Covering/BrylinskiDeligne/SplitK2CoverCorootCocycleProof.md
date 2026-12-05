# Steinberg's cocycle formula at every root of the `K₂` cover

## Result

The theorem
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.corootSectionCocycleStatement_holds`
proves
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.CorootSectionCocycleStatement.{u, v}`
at arbitrary universe levels `u` (the field) and `v` (the middle group of the
extension), with no further hypothesis. The statement is in the module
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverWeylLifts`. It says: for every
field \(k\), every split pinning \(p\) of a connected reductive group \(G\) over
\(\operatorname{Spec} k\) with simply connected derived cover
\(C \to D \to G\) and compatible pinning \(q\), Chevalley Lie data and a
Chevalley model \(M\) of \(q\), a Weyl-invariant quadratic form \(Q\), a
bisector datum \(\delta\), every cover `S : SteinbergTorusCover q M δ E` of
\(G(k)\) by \(K_2(k)\), every root \(\alpha\) of \(C\) and all
\(a, b \in k^\times\),
\[
s_\alpha(a)\,s_\alpha(b) = s_\alpha(ab)\,\{a,b\}^{Q(\alpha_G^\vee)},
\]
where \(s_\alpha\) is `S.corootSection α`, \(\{a,b\}\) is `MilnorK2.symbol k a b`
pushed into the middle group by `S.extension.inl`, and \(\alpha_G^\vee\) is the
coroot `p.rootDatum.coroot (q.indexEquiv α)` of the matched root of \(G\). The
field may be finite of any size and characteristic, and the root system may be
reducible, have rank-one components or be empty.

The module `SplitK2CoverWeylLifts` proves the formula at simple roots
(`SteinbergTorusCover.corootSection_mul_simple`). This module extends it to all
roots.

## Notation

Write \(\tilde x_\alpha(t)\) for `S.rootLift α t`, \(\tilde n_\alpha(a)\) for
`S.weylLift α a` and \(s_\alpha(a)\) for `S.corootSection α a`, and \(-\alpha\)
for `(chevalleySteinbergData CD .atLeastTwo).opposite α`. Write
\(\rho\) for `S.extension.rightHom`, the projection of the middle group \(E\)
onto \(G(k)\). Its kernel is the image of \(K_2(k)\) and is central
(`S.central`). The module `SplitK2CoverWeylLifts` provides
\(\tilde n_\alpha(a) = \tilde x_\alpha(a)\tilde x_{-\alpha}(-a^{-1})\tilde x_\alpha(a)\)
(`weylLift_eq`), the trijection identity with the roles of \(\alpha\) and
\(-\alpha\) exchanged (`weylLift_eq_opposite`),
\(\tilde n_\alpha(-a) = \tilde n_\alpha(a)^{-1}\) (`weylLift_neg`),
\(\tilde n_\alpha(a)\tilde x_\alpha(u)\tilde n_\alpha(a)^{-1} = \tilde x_{-\alpha}(-a^{-2}u)\)
(`conj_weylLift_rootLift`), \(s_\alpha(a) = \tilde n_\alpha(a)\tilde n_\alpha(-1)\)
(`corootSection_eq`) and additivity of \(\tilde x_\alpha\) (`rootLift_add`).

## Elementary lemmas

- `eq_one_of_add_of_mul_invariant`: if \(\zeta\) maps a field \(k\) to a group,
  \(\zeta(s+t) = \zeta(s)\zeta(t)\), and \(\zeta(ct) = \zeta(t)\) for some
  \(c \ne 1\), then \(\zeta = 1\). Indeed, with \(r = t/(c-1)\) one has
  \(cr = r + t\), so \(\zeta(r) = \zeta(r)\zeta(t)\).
- `milnorK2Symbol_one_left`, `milnorK2Symbol_inv_left`,
  `milnorK2Symbol_one_right`, `milnorK2Symbol_inv_right`: \(\{1,b\} = 1\),
  \(\{a^{-1},b\} = \{a,b\}^{-1}\) and the same in the second variable, from the
  bimultiplicativity of the symbol (`SteinbergSymbol.map_mul_left`,
  `SteinbergSymbol.map_mul_right`).
- `conj_central_mul`: if \(c\) and \(z\) are central then
  \((cs)(zx)(cs)^{-1} = z\,(sxs^{-1})\).

## The defect lies in the central image of `K₂`

`steinbergHom_torusDefect` identifies
\(s_\alpha(a)s_\alpha(b)s_\alpha(ab)^{-1}\) with the image under
`S.steinbergHom` of the torus defect `FullSteinbergGroup.torusDefect`.
`rightHom_corootDefect` shows that it lies over \(1\): by
`S.rightHom_steinbergHom` its image in \(G(k)\) is the image of the torus
defect under `pinnedFullSteinbergProjection`, which is trivial
(`pinnedFullSteinbergProjection_torusDefect`). Hence the defect lies in the
image of \(K_2(k)\) (`S.extension.range_inl_eq_ker_rightHom`).
`mem_center_of_rightHom_eq_one` and `inl_mem_center` record that elements over
\(1\), and elements of the image of \(K_2(k)\), are central.

## Finite fields

`corootSection_mul_of_finite`: over a finite field every element of
\(K_2(k)\) is \(1\) (`MilnorK2.eq_one_of_finite`). So the defect, which is the
image of an element of \(K_2(k)\), is \(1\), and so is the factor
\(\{a,b\}^{Q(\alpha_G^\vee)}\). Both sides of the formula are then
\(s_\alpha(ab)\).

## Rank-one identities

- `weylLift_opposite`: \(\tilde n_{-\alpha}(-a^{-1}) = \tilde n_\alpha(a)\). Expand
  the left side with `weylLift_eq` at \(-\alpha\), use that `opposite` is an
  involution, and compare with `weylLift_eq_opposite` at \(\alpha\).
- `conj_corootSection_rootLift`: \(s_\alpha(u)\,\tilde x_\alpha(t)\,s_\alpha(u)^{-1} = \tilde x_\alpha(u^2t)\).
  Write \(s_\alpha(u) = \tilde n_\alpha(u)\tilde n_\alpha(-1)\). Conjugation by
  \(\tilde n_\alpha(-1)\) sends \(\tilde x_\alpha(t)\) to \(\tilde x_{-\alpha}(-t)\).
  Then, since \(\tilde n_\alpha(u) = \tilde n_{-\alpha}(-u^{-1})\), conjugation by
  \(\tilde n_\alpha(u)\) sends \(\tilde x_{-\alpha}(-t)\) to
  \(\tilde x_\alpha(u^2 t)\) (`conj_weylLift_rootLift` at \(-\alpha\)).
- `corootSection_opposite`: \(s_{-\beta}(a) = s_\beta(-a^{-1})\,s_\beta(-1)^{-1}\).
  This follows from \(s_{-\beta}(a) = \tilde n_{-\beta}(a)\tilde n_{-\beta}(-1)\),
  `weylLift_opposite` at \(-\beta\) applied to \(a\) and to \(-1\), and
  \(\tilde n_\beta(-1) = \tilde n_\beta(1)^{-1}\).

## Transport by conjugation and rigidity

Let \(n \in E\) and let \(i, j\) be roots of \(C\) such that, for every \(t\),
\(\rho(n\tilde x_i(t)n^{-1}) = \rho(\tilde x_j(t))\) and
\(\rho(n\tilde x_{-i}(t)n^{-1}) = \rho(\tilde x_{-j}(t))\).

- `rightHom_conj_corootSection`: then
  \(\rho(n s_i(a) n^{-1}) = \rho(s_j(a))\), because \(s_\alpha(a)\) is a word in
  \(\tilde x_{\pm\alpha}\).
- `conj_rootLift_eq` (rigidity): if moreover \(u\) is a unit with
  \(u^2 \ne 1\), then \(n\tilde x_i(t)n^{-1} = \tilde x_j(t)\) exactly. Put
  \(\zeta(t) = n\tilde x_i(t)n^{-1}\,\tilde x_j(t)^{-1}\). It lies over \(1\), so
  it is central, and additivity of \(\tilde x_i\) and \(\tilde x_j\) gives
  \(\zeta(s+t) = \zeta(s)\zeta(t)\). By the first point,
  \(c = n s_i(u) n^{-1}\,s_j(u)^{-1}\) is central. Conjugating
  \(s_i(u)\tilde x_i(t)s_i(u)^{-1} = \tilde x_i(u^2t)\) by \(n\) and using
  `conj_central_mul` gives
  \(\zeta(t)\,\tilde x_j(u^2t) = \zeta(u^2t)\,\tilde x_j(u^2t)\), so
  \(\zeta(u^2t) = \zeta(t)\). By `eq_one_of_add_of_mul_invariant` with
  \(c = u^2\), \(\zeta = 1\).
- `conj_corootSection_eq`: under the same hypotheses
  \(n s_i(a) n^{-1} = s_j(a)\). Apply the rigidity at \(i\) and at \(-i\); the
  hypotheses at \(-i\) are those at \(i\) because `opposite` is an involution.

## Weyl transport from a simple root

`rightHom_rootLift_eq_map` writes \(\rho(\tilde x_\alpha(t))\) as the image
under `derivedMap` of the signed root point `pinnedSteinbergRoot q.pinning M α t`
(from `rightHom_rootLift` and `pinnedFullSteinbergProjection_rootGenerator`).

`exists_conj_rootLift_of_isPos`: for a positive root \(j\) of \(C\),
`ChevalleyData.ChevGroup.exists_rootRankOne_eq_conj_simple` gives a simple root
\(i\), an element \(w\) of the Weyl group with \(w(i) = j\) and a rational point
\(g\) of the Chevalley model such that `M.rootRankOne j` is `M.rootRankOne i`
followed by conjugation by \(g\). The projection \(\rho\) is surjective, so some
\(n \in E\) lies over the image of \(g\) in \(G(k)\) (through the pinned
isomorphism `q.pinning.chevalleyIso M` and `derivedMap`). Since
`M.rootRankOne j` sends the upper and lower unipotent matrices with entry \(t\)
to the signed root points of \(j\) and of \(-j\) (`rootRankOne_upper`,
`rootRankOne_lower`), and the same holds for \(i\), \(n\) satisfies the two
hypotheses of the previous section for \(i\) and \(j\).

## The quadratic form on Weyl-conjugate coroots

- `coverForm_coroot_indexHom`: the pulled-back form `coverForm q Q` on the
  cocharacters of \(C\) takes the same value on the coroot of \(i\) and on the
  coroot of \(g(i)\) for every \(g\) in the Weyl group of \(C\). The proof is by
  induction on the Weyl group (`RootPairing.weylGroup.induction`): a reflection
  \(s_l\) sends the coroot of \(i\) to the coreflection of that coroot
  (`RootPairing.coroot_reflectionPerm`), and the form is invariant under
  coreflections (`isWeylInvariant_iff_coreflection` applied to the Weyl
  invariance of `coverForm q Q`).
- `form_coroot_weylGroupToPerm`: hence
  \(Q(\alpha_{w(i),G}^\vee) = Q(\alpha_{i,G}^\vee)\), because the pulled-back form
  at a coroot of \(C\) is \(Q\) at the matched coroot of \(G\)
  (`coverForm_coroot`).
- `form_coroot_opposite`: likewise \(Q(\alpha_{-\beta,G}^\vee) = Q(\alpha_{\beta,G}^\vee)\),
  since \(-\beta\) is the image of \(\beta\) under the reflection \(s_\beta\)
  (`chevalleySteinbergData_opposite`, `negIndex_apply`).

## The cocycle formula

- `corootSection_mul_of_isPos`: over an infinite field, at a positive root
  \(j\). Choose \(u \in k^\times\) with \(u^2 \ne 1\)
  (`exists_unit_sq_ne_one_of_infinite`), and \(i\), \(w\), \(n\) as above. By
  `conj_corootSection_eq`, \(s_j(x) = n s_i(x) n^{-1}\) for all \(x\). Conjugate
  the simple-root formula `corootSection_mul_simple` at \(i\) by \(n\); the
  central factor \(\{a,b\}^{Q(\alpha_{i,G}^\vee)}\) is unchanged, and
  \(Q(\alpha_{i,G}^\vee) = Q(\alpha_{j,G}^\vee)\) by `form_coroot_weylGroupToPerm`.
- `corootSection_mul_opposite`: if \(s_\beta(x)s_\beta(y) = s_\beta(xy)\{x,y\}^e\)
  for all \(x, y\), then the same holds at \(-\beta\) with the same exponent
  \(e\). Write \(s_{-\beta}(a) = s_\beta(-a^{-1})s_\beta(-1)^{-1}\). The formula at
  \(\beta\) for \((-1, b^{-1})\) and for \((-a^{-1}, b^{-1})\) gives
  \(s_{-\beta}(a)s_{-\beta}(b) = s_{-\beta}(ab)\cdot\{-a^{-1},b^{-1}\}^e\{-1,b^{-1}\}^{-e}\),
  and \(\{-a^{-1},b^{-1}\}\{-1,b^{-1}\}^{-1} = \{a^{-1},b^{-1}\} = \{a,b\}\) by
  bimultiplicativity.
- `corootSection_mul`: the formula at every root. Over a finite field use
  `corootSection_mul_of_finite`. Over an infinite field, a root is positive or
  the opposite of a positive root (`RootPairing.Base.IsPos.neg_iff_not`); in the
  second case combine `corootSection_mul_opposite` and `form_coroot_opposite`.
- `corootSectionCocycleStatement_holds` applies `corootSection_mul`.

The finite case is needed because the rigidity step requires a unit whose square
is not \(1\), which fails over the fields with two and three elements.

## Sources

- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
  K₂*, Publ. Math. IHÉS 94 (2001), 5–85: §11.1, the section \(s[n]\) of the
  extension over the torus of a rank-one subgroup and Steinberg's cocycle
  (11.1.4), with value \(Q(\alpha_+^\vee)\{a,b\}\) (additive notation for
  \(K_2\)) on the coroot (11.1.5), printed p. 73 (PDF p. 69); the
  \(\mathrm{SL}(2)\)-subgroups \(S_\alpha\) of all roots in §11.2, printed
  p. 74 (PDF p. 70). Literature ID `brylinski-deligne-2001-central-extensions`,
  SHA-256 `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`.
- W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), 187–275: §2.4, the lifts
  \(\tilde n_\alpha(t) = \tilde x_\alpha(t)\tilde x_{-\alpha}(-t^{-1})\tilde x_\alpha(t)\)
  and the section \(s_\alpha(\alpha^\vee(t)) = \tilde n_\alpha(t)\tilde n_\alpha(-1)\),
  printed pp. 197–198 (PDF pp. 215–216). Literature ID
  `gan-gao-2018-langlands-weissman-program`, SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
- R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66
  (2016): Chapter 3, Lemma 19, the words \(w_\alpha(t)\), \(h_\alpha(t)\), and
  Lemma 20(b), \(\omega_\alpha x_\beta(t)\omega_\alpha^{-1} = x_{w_\alpha\beta}(ct)\),
  printed pp. 22–23 (PDF pp. 35–36), the Weyl transport of root subgroups used
  here in \(G(k)\) through `exists_rootRankOne_eq_conj_simple`. Literature ID
  `steinberg-2016-lectures-chevalley-groups`, SHA-256
  `e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.

The sources state the cocycle formula for the algebraic section of the
Brylinski–Deligne extension. Here \(s_\alpha\) is defined in an extension of
abstract groups through the Steinberg generators, and the proof works in that
group: it transports the simple-root formula along the Weyl group with the
rigidity argument above, instead of comparing with the algebraic construction.
