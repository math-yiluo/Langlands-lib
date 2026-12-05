# Covers of GLᵣ: Kazhdan–Patterson forms and Kazhdan–Patterson covers

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverKazhdanPatterson`
states two propositions about split \(K_2\) covers of the general linear group
\(\mathrm{GL}_r\). Neither proposition is proved in this module.

- `KazhdanPattersonFormStatement` says that in diagonal coordinates the Weyl-invariant
  integral quadratic forms on the cocharacter lattice of \(\mathrm{GL}_r\) that
  take the value \(-1\) at every coroot are exactly the Kazhdan–Patterson forms
  \(Q_c(y) = c\,(\sum_i y_i)^2 + \sum_{i<j} y_i y_j\), \(c \in \mathbb{Z}\), and
  every \(Q_c\) is Weyl invariant.
- `SplitK2Cover.KazhdanPattersonPushoutEquivStatement` compares the push-out of a split
  \(K_2\) cover of \(\mathrm{GL}_r(k)\) with quadratic form \(Q_c\) along a
  Steinberg symbol \(s\) with the Kazhdan–Patterson cover of \(\mathrm{GL}_r(k)\)
  built from \(s\) and \(c\) with the prescribed values on the Steinberg defects.
  When the coefficient group has exponent dividing \(n\) and \(n\) is invertible
  in \(k\), the two covers are isomorphic by a map that is the identity on the coefficients and lies
  over the identification of \(\mathrm{GL}_r(k)\) with the rational points.

The form \(Q_c\) is the Library's
`Langlands.Covering.Dual.kazhdanPattersonForm r c`, a quadratic form on
\(\mathbb{Z}^r\) defined in `Langlands.Covering.Dual.CoverDualInstances` from the
upper triangular matrix with \(c\) on the diagonal and \(2c + 1\) above it. That
module computes its polarization and proves its value \(-1\) at every difference
\(e_a - e_b\) (`kazhdanPattersonForm_single_sub_single`) and its invariance under
permutations of the coordinates (`kazhdanPattersonForm_comp_perm`).

## Setting

The notation is that of the modules
`Langlands.GroupScheme.Reductive.GeneralLinearDiagonalPinningStatement`,
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`,
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverPushout` and
`Langlands.Covering.KazhdanPatterson.SteinbergPushout`.

- \(k\) is a field, \(r\) a natural number and
  `p : SplitPinning (GeneralLinear.groupScheme (Fin r) (CommRingCat.of k))` a
  split pinning of \(\mathrm{GL}_r\) over \(\operatorname{Spec} k\), with
  cocharacter lattice \(Y\) = `cocharacterLattice p.torus`.
- `e : Y ≃+ (Fin r → ℤ)` is an additive isomorphism with
  `GeneralLinear.IsDiagonalCoordinates p e`: every cocharacter \(y\) sends a
  unit \(a \in k^\times\) to the diagonal matrix
  \(\operatorname{diag}(a^{e(y)_1}, \dots, a^{e(y)_r})\) of
  \(\mathrm{GL}_r(k)\), the coroots are exactly the differences
  \(e_a - e_b\) (\(a \ne b\)) of standard basis vectors, and the root with
  coroot \(e_a - e_b\) is the character \(y \mapsto e(y)_a - e(y)_b\). In these
  coordinates the reflection of a root acts on \(\mathbb{Z}^r\) as a
  transposition of two coordinates, and the Weyl group acts as the full
  symmetric group \(S_r\). The first condition concerns \(k\)-points only: as
  explained in `GeneralLinearDiagonalPinningStatement`, over \(\mathbb{F}_2\)
  the conditions determine neither the embedded torus nor `e`. This does not
  matter here. `KazhdanPattersonFormStatement` uses only the conditions on
  roots and coroots, which concern the lattice \(Y\) and not the field. In
  `KazhdanPattersonPushoutEquivStatement`, over an infinite field the first
  condition fixes `e`, and the images of the points \(y(a)\) are diagonal
  matrices that generate the diagonal subgroup of \(\mathrm{GL}_r(k)\); over a finite field every Steinberg symbol is trivial, so both
  extensions are split (see the end of the next section).
- \(Q\) is a Weyl-invariant integral quadratic form on \(Y\)
  (`WeylInvariantQuadraticForm p`), and `Q.form (p.rootDatum.coroot j)` is its
  value \(Q(\alpha_j^\vee)\) at the coroot of the root \(\alpha_j\).
- For the second statement, \(C \xrightarrow{\pi} D \xrightarrow{d}
  \mathrm{GL}_r\) are the simply connected cover of the derived group followed
  by its inclusion, with proof `h : IsSimplyConnectedDerivedCover d π`;
  `q : p.DerivedCoverPinning d π h` is a compatible pinning of \(C\), `CD`
  Chevalley Lie data and `M` a Chevalley model of `q.pinning` over \(k\);
  `δ : BisectorDatum p Q` is a bisector datum of \(Q\), and
  `S : SteinbergTorusCover q M δ E` is a central extension of
  \(\mathrm{GL}_r(k)\) by Milnor's \(K_2(k)\) with middle group \(E\), as in
  `SplitK2Cover`.
- \(A\) is a commutative group, `s : SteinbergSymbol k A` a Steinberg symbol,
  and `SplitK2CoverPushout.Cover S s` with the extension
  `SplitK2CoverPushout.extension S s` of the rational points of
  \(\mathrm{GL}_r\) by \(A\) is the push-out of `S.extension` along the
  homomorphism \(K_2(k) \to A\) induced by \(s\).
- `TypeASteinbergGroup r k` is the Steinberg group of
  \(\mathrm{SL}_{r+1}(k)\), `typeASteinbergProjection r k` its projection onto
  \(\mathrm{SL}_{r+1}(k)\), and `typeASteinbergDefect (TypeARoot.simple i) x y`
  the torus defect \(h_i(x)h_i(y)h_i(xy)^{-1}\) of the \(i\)-th simple root at
  \(x, y \in k^\times\), an element of the kernel of the projection.
- `GeneralLinear.rationalPointsEquiv r (CommRingCat.of k)` identifies the
  rational points of the group scheme \(\mathrm{GL}_r\) with the matrix group
  \(\mathrm{GL}_r(k)\).

The module uses the trivial action of a group on a coefficient group
(`Langlands.trivialCoefficientAction`) as a local instance, as the modules it
builds on do.

## The statements

### `KazhdanPattersonFormStatement`

This statement has one universe parameter, for the field. For every field
\(k\), every natural number \(r\), every split pinning `p` of
\(\mathrm{GL}_r\) over \(k\) and every `e` with
`GeneralLinear.IsDiagonalCoordinates p e`:

1. for every integer \(c\) there is a Weyl-invariant quadratic form \(Q\) on
   \(Y\) with \(Q(y) = Q_c(e(y))\) for all \(y\);
2. a Weyl-invariant quadratic form \(Q\) on \(Y\) satisfies
   \(Q(\alpha_j^\vee) = -1\) for every root \(\alpha_j\) if and only if there
   is an integer \(c\) with \(Q(y) = Q_c(e(y))\) for all \(y\).

Here is why it holds. Since the Weyl group acts on \(\mathbb{Z}^r\) through
\(e\) by permuting coordinates, part 1 is the permutation invariance of \(Q_c\).
For part 2, a quadratic form on \(\mathbb{Z}^r\) invariant under all
permutations of the coordinates has the shape
\(a \sum_i y_i^2 + b \sum_{i<j} y_i y_j\); its value at \(e_a - e_b\) is
\(2a - b\), so value \(-1\) at the coroots means \(b = 2a + 1\), that is, the
form is \(Q_a\). Conversely \(Q_c(e_a - e_b) = -1\). For \(r \le 1\) there are
no roots: the condition on coroots is empty, and every form on
\(\mathbb{Z}^r\) is some \(Q_c\) (\(c\,y_1^2\) for \(r = 1\), the zero form for
\(r = 0\)). The statement therefore has no restriction on \(r\).

### `SplitK2Cover.KazhdanPattersonPushoutEquivStatement`

This statement has universe parameters `u` for the field and for the
coefficient group \(A\) (they lie in the same universe, as in
`KazhdanPatterson.steinbergKPCocycle`) and `v` for \(E\). Let \(k\), `p`, `e`
be as above with `GeneralLinear.IsDiagonalCoordinates p e`, and take any data
\(D\), \(C\), `d`, `π`, `h`, `q`, `CD`, `M`, any Weyl-invariant form \(Q\) and
any integer \(c\) with \(Q(y) = Q_c(e(y))\) for all \(y\), any bisector datum
`δ` of \(Q\) and any cover `S : SteinbergTorusCover q M δ E`. Let
`s : SteinbergSymbol k A`, let \(n\) be a natural number with
\(n \ne 0\) in \(k\) and \(a^n = 1\) for every \(a \in A\), and assume

- `hc`: the kernel of `typeASteinbergProjection r k` is central in
  `TypeASteinbergGroup r k`;
- `ρ`: a homomorphism from that kernel to \(A\) with
  \(\rho(h_i(x)h_i(y)h_i(xy)^{-1}) = s(x, y)^{-1}\) for every simple root
  \(i\) of \(\mathrm{SL}_{r+1}\) and all \(x, y \in k^\times\).

Then there is a group isomorphism
\[
\Phi : \texttt{SplitK2CoverPushout.Cover S s} \xrightarrow{\ \sim\ }
\big(\texttt{steinbergKPCocycle hc ρ n hn hA s.toPairing c}\big)\texttt{.Extension}
\]
such that \(\Phi\) sends the image of every \(a \in A\) in the push-out to the
image of \(a\) in the Kazhdan–Patterson extension, and the projection of
\(\Phi(z)\) to \(\mathrm{GL}_r(k)\) is the image under
`GeneralLinear.rationalPointsEquiv` of the projection of \(z\) to the rational
points of \(\mathrm{GL}_r\), for every \(z\).

The target is the Library's Kazhdan–Patterson cover. `steinbergKPCocycle`
takes the factor set of the normalized Bruhat section of the push-out of the
Steinberg extension of \(\mathrm{SL}_{r+1}(k)\) along `ρ`, pulls it back to
\(\mathrm{GL}_r(k)\) along \(g \mapsto \operatorname{diag}(g, \det g^{-1})\) and
applies the determinant twist; `s.toPairing` is \(s\) as a bimultiplicative
map.
Under the hypothesis on `ρ` (with `s.toPairing` for the pairing \(H\), so that
\(H^{-1}(x, y) = s(x, y)^{-1}\)), `KazhdanPatterson.steinbergKPCocycle_diagonal`
evaluates it on diagonal matrices as
\[
\sigma(\operatorname{diag}(t), \operatorname{diag}(u)) =
\prod_{i<j} s(t_i, u_j) \cdot s\big(\textstyle\prod_i t_i, \prod_i u_i\big)^{c}.
\]

The two sides agree in these respects.

- **Torus.** \(Q_c(e_i) = c\), and the polarization of \(Q_c\) has
  \(B(e_i, e_i) = 2c\) and \(B(e_i, e_j) = 2c + 1\) for \(i \ne j\). The
  bisector \(D(e_i, e_j) = c\) for \(i \ge j\), \(D(e_i, e_j) = c + 1\) for
  \(i < j\) satisfies \(D(y, y) = Q_c(y)\), and its torus cocycle
  \(\prod_{i,j} s(t_i, u_j)^{D(e_i, e_j)}\) is the diagonal formula above. A
  different bisector \(D'\) of the same form gives an isomorphic torus cover.
  The difference \(D-D'\) is alternating, so one can write it as
  \(U-U^{\mathsf T}\) for an integral bilinear form \(U\). Writing \(\sigma_D\)
  for the cocycle of \(D\), the ratio \(\sigma_D(t,u)/\sigma_{D'}(t,u)\)
  equals \(b(tu)/(b(t)b(u))\), where \(b(t)=\prod_{i,j}s(t_i,t_j)^{U(e_i,e_j)}\).
- **Roots.** \(Q_c\) takes the value \(-1\) at every coroot. In the
  Brylinski–Deligne cover the torus defect of a root at \((x, y)\) is
  \(\{x, y\}^{Q(\alpha^\vee)} = \{x, y\}^{-1}\), which the push-out sends to
  \(s(x, y)^{-1}\); this is the hypothesis on `ρ`.
- **Derived group.** For \(r\ge 1\), the derived group \(\mathrm{SL}_r\) is
  simply connected and \(Y/Y^{\mathrm{sc}}\cong\mathbb{Z}\) via the sum of
  coordinates. Thus the coroot lattice is a direct summand of \(Y\). Any
  change of the homomorphism \(\eta\) on the coroot lattice extends to \(Y\),
  so it can be absorbed in the torus comparison. Together with the change of
  section for \(D\), this gives independence of the bisector datum. For
  \(r=0\) the lattice is zero and both extensions are over the trivial group.

A proof can compare the two extensions on \(\mathrm{SL}_r(k)\) (both are
push-outs of its Steinberg extension along the same values on the torus
defects), on the diagonal torus (by the formula above), and on the root
subgroups (both have unique splittings on the root subgroups, since \(A\) has
exponent dividing \(n\) and \(n\) is invertible in \(k\)). For \(r\ge 1\),
\(\mathrm{GL}_r(k)\) is the semidirect product of \(\mathrm{SL}_r(k)\) and the
determinant section \(a\mapsto\operatorname{diag}(a,1,\dots,1)\). Conjugation
by lifts of this section agrees on the root group lifts by uniqueness, so the
comparison on \(\mathrm{SL}_r(k)\) and on the determinant section gives the
comparison on the whole group.

The simple-root defects generate the kernel of the Steinberg projection. For
\(r\ge 2\), `Langlands.KazhdanPatterson.TypeAKernel.ker_eq` identifies the
kernel as the normal closure of the torus defects, and `TypeAKernel.defect_eq_d`
identifies each defect with the one at the first simple root for the same
arguments. Centrality makes this normal closure the subgroup generated by
these defects. For \(r=1\), `typeARankOneMatsumotoKernel` identifies the
generators of the symplectic symbol presentation directly with the
simple-root defects. For \(r=0\), there are no roots and the Steinberg group is
trivial. Thus `ρ` is determined by its values on the simple-root defects.
Over a finite field every Steinberg symbol is trivial by
`Langlands.KTheory.MilnorK2.eq_one_of_finite`. Then `ρ` is trivial as well
and both extensions split.

## Mathematical origin

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, source ID `kazhdan-patterson-1984-metaplectic-forms`, SHA-256
`0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`. In §0.1,
for a local field \(F\) with \(n\) roots of unity and the \(n\)-th Hilbert
symbol, they note that \(\mathrm{GL}_r(F)\) embeds in \(\mathrm{SL}_{r+1}(F)\)
by \(g \mapsto \operatorname{diag}(\det(g)^{-1}, g)\), so that the cover of
\(\mathrm{GL}_r(F)\) can be obtained by restriction from that of
\(\mathrm{SL}_{r+1}(F)\) (printed p. 38, PDF p. 5); they construct the cover of
\(\mathrm{GL}_r(F)\) by Matsumoto's method from the cocycle
\(\prod_{i<j}(h_i, h'_j)\) on the diagonal torus (printed pp. 39–40, PDF
pp. 6–7), and twist it by the determinant, multiplying the cocycle by
\((\det g, \det g')^{c}\) (printed p. 41, PDF p. 8). The Library's
`steinbergKPCocycle` and `steinbergKPCocycle_diagonal` follow this
construction, with the embedding \(g \mapsto \operatorname{diag}(g,
\det(g)^{-1})\) and for an arbitrary field and Steinberg symbol of exponent
dividing an invertible \(n\); the statement
`KazhdanPattersonPushoutEquivStatement` is formulated in the same generality,
which goes beyond the local fields and Hilbert symbols of the source.

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), source ID
`gan-gao-2018-langlands-weissman-program`, SHA-256
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`, §16.2,
printed pp. 267–268 (one-based PDF pp. 285–286). They take the Weyl-invariant
bilinear form on the cocharacter lattice of \(\mathrm{GL}_r\) with
\(B(e_i, e_i) = 2c\) and \(B(e_i, e_j) = 2c + 1\) for \(i \ne j\), note that
then \(Q(\alpha_i^\vee) = -1\), and state that the covers so obtained are exactly
those of Kazhdan and Patterson, with \(c\) the twisting parameter. They also
note that the pull-back along \(g \mapsto (g, \det(g)^{-1})\) of the cover of
\(\mathrm{SL}_{r+1}\) with \(Q(\alpha_i^\vee) = -1\) is the cover with
\(c = -1\). `KazhdanPattersonFormStatement` makes the first assertion precise
on the level of quadratic forms (the forms with value \(-1\) at the coroots are
exactly the \(Q_c\)), and `KazhdanPattersonPushoutEquivStatement` on the level
of the abstract extensions of \(\mathrm{GL}_r(k)\).

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
K₂*, Publ. Math. IHÉS 94 (2001), source ID
`brylinski-deligne-2001-central-extensions`, SHA-256
`24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`, §11.1,
printed pp. 72–73 (PDF pp. 68–69): formulas (11.1.4) and (11.1.5) give the
torus cocycle \(\{a, b\}^{Q(\alpha^\vee)}\) of the restriction to the
\(\mathrm{SL}_2\) of a root, which is the sign convention compared with the
hypothesis on `ρ` above.

The statements concern abstract groups of rational points over an arbitrary
field and claim nothing about topology.
