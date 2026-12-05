# Signed root points under change of field: the proof

## Result

The theorem `Langlands.Covering.BrylinskiDeligne.pinnedSteinbergRootBaseChange`
proves
`Langlands.Covering.BrylinskiDeligne.PinnedSteinbergRootBaseChangeStatement.{u}`
at an arbitrary universe level `u`, with no further hypothesis. The statement
is in the module
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverFieldChange`.

Let \(K/k\) be a field extension, \(\iota = \) `algebraMap k K`, and \(G\) an
affine group scheme over \(k\) with a split pinning `p`. Let `D` be Chevalley
Lie data of `p` with a Chevalley model `M` over \(k\). Let `pK : p.BaseChange K`
be a base change of the pinning, with Chevalley Lie data `DK` of `pK.pinning`
and a Chevalley model `MK` over \(K\). Write \(e\) for `pK.indexEquiv`, the
bijection from the root indices of `pK.pinning` to those of `p`. Write
\(x_b(t)\) for `pinnedSteinbergRoot p M b t` and \(x'_a(s)\) for
`pinnedSteinbergRoot pK.pinning MK a s`. Then there are signs
\(\varepsilon_a\in\mathbb Z^\times\), one for each root index \(a\) of
`pK.pinning`, such that

1. \(\varepsilon_a = 1\) for every simple root \(a\);
2. \(\varepsilon_{-a} = \varepsilon_a\), where the index of \(-a\) is
   `pK.pinning.rootDatum.reflectionPerm a a`;
3. `rationalExtend k K G` \((x_{e(a)}(t)) = x'_a(\varepsilon_a\,\iota(t))\)
   for all \(t \in k\).

The base change `pK` is part of the data, so no hypothesis on \(K/k\) (such
as algebraicity) is needed. The whole argument is the theorem
`exists_sign_rationalExtend_pinnedSteinbergRoot M pK MK`, and
`pinnedSteinbergRootBaseChange` only unfolds the statement.

## Proof

### Root maps after scalar extension

These results are in the namespace
`Langlands.GroupScheme.SplitPinning.BaseChange`. The root subgroups,
root maps and normalizers of `p` go over to those of `pK.pinning`.

- `subgroup_root_eq`: the root subgroup of `pK.pinning` at \(a\) is the base
  change of the root subgroup of `p` at \(e(a)\). Proof: the pinned torus of
  `pK.pinning` is identified with the base-changed torus by `pK.torusIso`
  and `pK.inclusion_eq`. Root subgroups are transported along this
  identification (`RelativeRoot.subgroup_comap_of_transport`), and the
  transported root is the base-changed root (`pK.root_eq`). Root subgroups
  commute with base change (`RelativeRoot.subgroup_baseChange`).
- `rootParametrization x`: for a root map `x : p.RootParametrization (e a)`,
  its scalar extension `x.fieldBaseChangeHom` is a root map of `pK.pinning`
  at \(a\). It is a monomorphism onto the base-changed root subgroup, a closed
  subgroup, and torus-equivariant, because the character of `pK.pinning` at
  \(a\) is the base-changed character of `p` at \(e(a)\).
- `rationalExtend_rationalPoint`: scalar extension of rational points sends
  the point of `x` at \(c\in k\) to the point of `rootParametrization x` at
  \(\iota(c)\) (`rationalExtend_eq_baseChangeBasePoint`,
  `baseChangeBasePoint_scalarPoint_comp`).
- `normalizedRootParametrization x`: for a simple root, the scalar extension
  of a normalized root map is normalized for `pK.pinning`. The derivative of
  `x.fieldBaseChangeHom` is the base change of the pinned vector, which is the
  pinned vector of `pK.pinning` by `pK.rootVector_eq`.
- `indexEquiv_reflectionPerm`: \(e(s_i j) = s_{e(i)}(e(j))\). Proof: the
  pairings agree (`latticePairing_congr`, `latticePairing_baseChange`,
  `pK.root_eq`, `pK.coroot_eq`). Hence the reflection formula
  \(s_i(\alpha_j) = \alpha_j - \langle\alpha_j,\alpha_i^\vee\rangle\alpha_i\)
  is carried from one root datum to the other. The roots of `p` are compared
  after base change, which is injective on characters of a split torus
  (`IsSplitTorus.characterLattice_baseChange_bijective`).
- `rationalExtend_mem_normalizerPoints`: scalar extension carries a rational
  point normalizing the pinned torus of `p` to one normalizing the pinned
  torus of `pK.pinning` (`normalizerPointsFieldExtend`, transported along
  `pK.torusIso` by `mem_normalizerPoints_transport_iff`).

### Simple Weyl points of a Chevalley model

`Langlands.GroupScheme.SplitExistence.ChevalleyData.ChevGroup.weylPoint_eq_steinbergW`
shows that the simple Weyl point
\(n_i = u_i(1)\,u_{-i}(-1)\,u_i(1)\) of a Chevalley group is its Weyl word
\(w_i(1) = x_i(1)\,x_{-i}(-1)\,x_i(1)\). The signed root points of a simple
root and of its opposite are unsigned (`steinbergX_simple`,
`steinbergX_opposite_simple`), and both sides have the matrix
\(x_i(1)\,x_{-i}(-1)\,x_i(1)\) in \(\mathrm{GL}_n\) (`pointsEquiv_weylPoint`,
`pointsEquiv_rootPt`, `φ_sl2Weyl_eq`). The embedding into
\(\mathrm{GL}_n\) is a monomorphism (`mono_i`).

### Signed root points of a pinned model

In the namespace `Langlands.Covering.BrylinskiDeligne`, for a split pinning
`p` and a Chevalley model `M`:

- `pinnedSteinbergRoot_injective`: \(t\mapsto x_a(t)\) is injective. It is
  the point of the transported root map at \(\pm t\)
  (`pinnedSteinbergRoot_eq_rationalPoint`), and rational points of a root map
  are injective (`RootParametrization.rationalPoint_injective`).
- `pinnedSteinbergRoot_zero`: \(x_a(0) = 1\).
- `pinnedSteinbergRoot_mem`: \(x_a(t)\) lies in the root subgroup of `p` at
  \(a\).
- `map_steinbergW`: the image in \(G(k)\) of the Weyl word
  \(w_a(d)\) of `M` is \(x_a(d)\,x_{-a}(-d^{-1})\,x_a(d)\), and
  `map_steinbergW_mem_normalizerPoints`: this image normalizes the pinned
  torus (from `steinbergW_mem_normalizerPoints` in the model, transported by
  `p.chevalleyIso M`).
- `exists_map_steinbergW_conj`: for a simple root \(i\) and any root \(b\)
  there is a sign \(\eta\) with
  \(w_i(1)\,x_b(t)\,w_i(1)^{-1} = x_{s_i b}(\eta t)\) for all \(t\), the image
  of \(w_i(1)\) being taken in \(G(k)\). This comes from the theorem
  `exists_weylPoint_conj_rootPt` for the unsigned root points, with
  \(n_i = w_i(1)\); the signs of \(x_b\) and \(x_{s_i b}\) are absorbed into
  \(\eta\).

### The scales

Fix `M`, `pK` and `MK`.

1. `exists_rationalExtend_pinnedSteinbergRoot`: for each root index \(a\) of
   `pK.pinning` there is \(c_a\in K^\times\) with
   `rationalExtend k K G` \((x_{e(a)}(t)) = x'_a(c_a\,\iota(t))\) for all
   \(t\). Proof: `rootParametrization` of the transported root map of `M` at
   \(e(a)\) and the transported root map of `MK` at \(a\) are two root maps
   of `pK.pinning` at \(a\). On rational points they differ by the nonzero
   scalar `RootParametrization.comparisonScalar`
   (`rationalPoint_eq_comparisonScalar`, `comparisonScalar_ne_zero`). The
   two signs \(\pm1\) of the signed root points go into \(c_a\).
2. `rationalExtend_pinnedSteinbergRoot_simple`: on a simple root the scalar
   extension of \(x_{e(a)}(t)\) is \(x'_a(\iota(t))\). Both signed root points
   are points of normalized root maps (`pinnedSteinbergRoot_simple`), and
   `normalizedRootParametrization` carries the one of `p` to one of
   `pK.pinning`. With injectivity, \(c_a = 1\) on simple roots.

From here on, \(c\) is any family satisfying the identity of step 1.

3. `scale_reflectionPerm_self`: \(c_{-a} = c_a^{-1}\). The Weyl word
   \(w_{e(a)}(1)\) of `M` has image normalizing the pinned torus of `p`. By
   `rationalExtend_mem_normalizerPoints`, its scalar extension normalizes the
   pinned torus of `pK.pinning`. By step 1 and `indexEquiv_reflectionPerm`
   this scalar extension equals
   \[
     x'_a(c_a)\;x'_{-a}(-c_{-a})\;x'_a(c_a).
   \]
   The Weyl word \(w_a(c_{-a}^{-1})\) of `MK` has image
   \[
     x'_a(c_{-a}^{-1})\;x'_{-a}(-c_{-a})\;x'_a(c_{-a}^{-1}),
   \]
   which also normalizes the torus. The middle factor
   \(x'_{-a}(-c_{-a})\) is a point other than \(1\) of the root subgroup of
   \(-a\), and the outer factors lie in the root subgroup of \(a\). So
   \((x'_a(c_a), x'_a(c_a))\) and
   \((x'_a(c_{-a}^{-1}), x'_a(c_{-a}^{-1}))\) are normalizing opposite factor
   pairs of the same point, and such a pair is unique
   (`RelativeRoot.IsOppositeFactorPair.eq`). By injectivity
   \(c_a = c_{-a}^{-1}\).
4. `exists_scale_reflectionPerm`: if \(c_j = 1\) on simple roots, then for a
   simple root \(j\) and any \(b\) there is a sign \(\eta\) with
   \(c_{s_j b} = \eta\,c_b\). By step 3, \(c_{-j} = 1\) too. So
   scalar extension sends the image of \(w_{e(j)}(1)\) of `M` to the image of
   \(w_j(1)\) of `MK`. Apply scalar extension to the conjugation identity of
   `exists_map_steinbergW_conj` in `M` at \(t = 1\). Compare with the same
   identity in `MK` at \(t = c_b\). This gives
   \(x'_{s_j b}(c_{s_j b}\eta_1) = x'_{s_j b}(\eta_2 c_b)\), where `M`
   contributes \(\eta_1\) and `MK` contributes \(\eta_2\). With
   \(\eta_1^2 = 1\) and injectivity, \(c_{s_j b} = \eta_1\eta_2\,c_b\).

### The signs

`exists_sign_rationalExtend_pinnedSteinbergRoot` chooses \(c\) by step 1.
Step 2 gives \(c_a = 1\) on simple roots. Every root index satisfies
\(c_b = \pm1\) in \(K\), by `RootPairing.Base.induction_reflect`. This is
induction over the roots: the simple roots are the base case, a simple
reflection is handled by step 4, and \(b\mapsto -b\) by step 3, as
\((\pm1)^{-1} = \pm1\). Put \(\varepsilon_a = 1\) if \(c_a = 1\) in \(K\)
and \(\varepsilon_a = -1\) otherwise. Then \(c_a = \varepsilon_a\) in \(K\),
which is the identity of the statement. \(\varepsilon_a = 1\) on simple
roots. \(\varepsilon_{-a} = \varepsilon_a\) because \(c_{-a} = c_a^{-1}\)
and \(c_a^{-1} = 1\) exactly when \(c_a = 1\). In characteristic \(2\) every
\(c_a\) is \(1\) and every \(\varepsilon_a\) is \(1\).

## Relation to the literature

A pinning fixes, for each simple root, a trivialization of its root space
(Conrad, Definition 6.1.1). This is why the two models agree exactly on
simple roots. A Chevalley basis is unique up to sign changes and
automorphisms (Steinberg, Chapter 1, Theorem 1 and Remark (a)). The statement
is the group-level form of the sign part of this remark. The proof here
follows Steinberg's way of moving root elements by the Weyl elements
\(\omega_\alpha = w_\alpha(1)\). By Lemma 19(a) and Lemma 20(b) of Chapter 3,
\(\omega_\alpha x_\beta(t)\omega_\alpha^{-1} = x_{w_\alpha\beta}(ct)\) with
\(c = \pm1\). The Lean proof uses this in its scheme-theoretic form
`exists_weylPoint_conj_rootPt` in the model. It does not compare Chevalley
bases directly; it compares the two root maps of a root over \(K\) by their
scalar and controls that scalar along simple reflections. The relation
\(c_{-a} = c_a^{-1}\) comes from the uniqueness of normalizing opposite
factor pairs, not from the bracket \([X_a, X_{-a}] = H_a\).

## Sources

- R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture
  Series 66 (2016): Chapter 1, Theorem 1 and Remark (a), printed p. 7 (PDF
  p. 20), on the uniqueness of a Chevalley basis up to sign changes and
  automorphisms; Chapter 3, Lemma 19, printed p. 22 (PDF p. 35), and
  Lemma 20, printed p. 23 (PDF p. 36), on the action of
  \(w_\alpha(t)\) and \(\omega_\alpha = w_\alpha(1)\) on root elements.
  `steinberg-2016-lectures-chevalley-groups`.
- B. Conrad, *Reductive group schemes*, in *Autour des schémas en groupes*
  I, Panoramas et Synthèses 42–43 (2014): §6.1, Definition 6.1.1, printed
  p. 186 (PDF p. 186), on pinnings.
  `conrad-2014-reductive-group-schemes`.
