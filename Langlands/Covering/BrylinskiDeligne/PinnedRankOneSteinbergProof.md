# Steinberg's presentation for a pinned split simply connected group of rank one: the proof

## Result

The theorem `Langlands.Covering.BrylinskiDeligne.pinnedRankOneSteinberg` proves
`Langlands.Covering.BrylinskiDeligne.PinnedRankOneSteinbergStatement.{w, u}` at arbitrary
universe levels `w` and `u`, with no further hypothesis. It depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`. The statement is in the module
`Langlands.Covering.BrylinskiDeligne.PinnedRankOneSteinbergStatement`; see its page for the
objects.

Let \(k\) be a field and \(G\) a split simply connected group over \(k\), with a pinning `p`
whose base has the single simple root \(\alpha\). Let `M` be a Chevalley model of integral
Chevalley data `D` on the based root datum of `p`. Write \(\mathrm{St}\) for
`SteinbergGroup k (chevalleySteinbergData D .one)` and \(\overline{\mathrm{St}}\) for its
torus-defect quotient. Then:

1. `pinnedTorusDefectProjection p M .one` \(:\overline{\mathrm{St}}\to G(k)\) is bijective;
2. `pinnedSteinbergProjection p M .one` \(:\mathrm{St}\to G(k)\) has central kernel, and one
   multiplicative equivalence from Matsumoto's symbol group \(S(k)\) onto the kernel sends
   \(c(a,b)\) to the torus defect at \(\alpha\);
3. if \(k\) is infinite, or finite with more than four elements and not with nine, then
   `pinnedSteinbergProjection p M .one` is a universal central extension for competing
   extensions with middle group in `Type w`.

The auxiliary declarations are public and lie in the namespace
`Langlands.Covering.BrylinskiDeligne.PinnedRankOne`. The module also uses the relabelling
constructions of `Langlands.Covering.BrylinskiDeligne.SteinbergRankOneRelabel`.

## Strategy

The Library proves the three results for \(\mathrm{SL}_2\) in type A coordinates:
`typeARankOneSteinbergPresentation`, `typeARankOneMatsumotoKernel` and, for universality,
the general rank-one theorem `steinbergRankOneUniversal`. The Library also has the
rank-one homomorphism `ChevalleyData.ChevGroup.rootRankOne` of `M` at a root \(\gamma\),
a homomorphism \(\varphi_\gamma:\mathrm{SL}_2(k)\to M(k)\). By `rootRankOne_upper`,
`rootRankOne_lower` and `rootRankOne_diag` it sends
\(\begin{pmatrix}1&t\\0&1\end{pmatrix}\) to the signed root point
\(x_\gamma(t)\) (`steinbergX`), \(\begin{pmatrix}1&0\\t&1\end{pmatrix}\) to
\(x_{-\gamma}(t)\), and \(\mathrm{diag}(u,u^{-1})\) to the coroot point of \(\gamma\) at
\(u\). The proof shows that \(\varphi_\alpha\) is injective. It then factors both Chevalley
projections through the type A projections onto \(\mathrm{SL}_2(k)\), followed by
\(\varphi_\alpha\) and the pinned isomorphism `p.chevalleyIso M`.

## The two roots

`negIndex_ne_self` says that the negative of a root index \(a\) differs from \(a\). Its
root is \(-\gamma\) for the root \(\gamma\) of \(a\). If the two indices were equal, then
\(\gamma=-\gamma\), and pairing with the coroot of \(a\) would give \(2=-2\).

`eq_or_eq_negIndex` says that if the base has support \(\{a\}\) and the root datum is
reduced, every root index is \(a\) or its negative. By `RootPairing.Base.exists_root_eq_sum_int`
every root is an integral multiple of the root of \(a\). The two roots are therefore
linearly dependent over \(\mathbb Z\) (`LinearIndependent.pair_iff`). Reducedness
(`RootPairing.IsReduced.eq_or_eq_neg`) gives that they are equal or opposite, and the root
map is injective.

## Injectivity criterion on \(\mathrm{SL}_2\)

Write \(U(t)\), \(L(t)\), \(D(u)\) and \(w\) for `sl2Upper t`, `sl2Lower t`, `sl2Diag u`
and `sl2Weyl`.

- `eq_upper_mul_lower_mul_upper`: a matrix
  \(g=\begin{pmatrix}p&q\\r&s\end{pmatrix}\in\mathrm{SL}_2(k)\) with \(r\ne0\) equals
  \(U\bigl(\tfrac{p-1}{r}\bigr)\,L(r)\,U\bigl(\tfrac{s-1}{r}\bigr)\). The entries are
  compared one by one, using \(ps-qr=1\) for the upper right entry.
- `weyl_conj_lowerLeft`: the lower left entry of \(wgw^{-1}\) is \(-q\).
- `lowerLeft_eq_zero_of_map_eq_one`: let \(\varphi:\mathrm{SL}_2(k)\to H\) be a homomorphism
  and \(B\le H\) a subgroup. Assume \(\varphi(U(t))\in B\) for all \(t\) and
  \(\varphi(L(t))\notin B\) for \(t\ne0\). Then every \(g\) with \(\varphi(g)=1\) has
  \(r=0\). Otherwise the decomposition above gives
  \(\varphi(L(r))=\varphi(U(\cdot))^{-1}\varphi(U(\cdot))^{-1}\in B\).
- `injective_of_borel`: if moreover \(\varphi(D(u))=1\) only for \(u=1\), then \(\varphi\)
  is injective. A kernel element \(g\) has \(r=0\). The kernel element \(wgw^{-1}\) has
  lower left entry \(-q\), so \(q=0\) too. Then \(ps=1\), \(g=D(p)\), and so \(p=1\).

## Injectivity of the rank-one homomorphism

`pointMatrix C M` is the matrix evaluation \(M(k)\to\mathrm{GL}_n(k)\) of the rational
points of a Chevalley model. It composes `rationalPoints.map M.i` with
`GeneralLinear.pointsEquiv` and the ring isomorphism `Scheme.ΓSpecIso`. Two lemmas compute
it on root and coroot points:

- `pointMatrix_rootPt`: a root point goes to the Chevalley matrix `C.x i t`. This uses
  `pointsEquiv_rootPt` and `ChevalleyData.x_map`.
- `pointMatrix_corootPt`: a coroot point goes to `C.torusHom` of the character
  \(\lambda\mapsto u^{\langle\lambda,\gamma^\vee\rangle}\) (`ChevalleyData.corootChar`).
  This uses `pointsEquiv_torusPt` and `ChevalleyData.torusHom_map`.

`rootRankOne_injective` assumes that the root index \(a\) is positive and that some
character \(\xi\) satisfies \(\langle\xi,a^\vee\rangle=1\). It then shows that
`M.rootRankOne a` is injective. The proof applies `injective_of_borel` to
\(\varphi=\)`pointMatrix C M`\(\circ\varphi_a\) with \(B\) the Chevalley model's Borel
subgroup `C.borelSub k`, viewed as a subgroup of \(\mathrm{GL}_n(k)\). It is the subgroup
generated by the Chevalley torus and the positive root groups, not the full upper
triangular subgroup of \(\mathrm{GL}_n(k)\):

- \(\varphi(U(t))\) is the matrix of the positive root \(a\) at \(\pm t\), which lies in
  `C.borelSub k` (`ChevalleyData.x_mem_borelSub`).
- \(\varphi(L(t))\) is the matrix of the negative root index at \(\pm t\). The linear form
  \(\ell\) of the Chevalley data is negative on that root (`ℓ_reflectionPerm_self`,
  `ℓ_root_pos`). For \(t\ne0\), `x_not_mem_btSub_of_neg` puts this matrix outside the block
  triangular subgroup `btSub`, which contains `C.borelSub k` (`borelSub_le_btSub`).
- \(\varphi(D(u))\) is `C.torusHom` of the coroot character at \(u\). By
  `ChevalleyData.torusHom_injective`, if it is \(1\) then the character is trivial.
  Evaluating it at \(\xi\) gives \(u^{\langle\xi,a^\vee\rangle}=u=1\).

So the composite is injective, and hence so is `M.rootRankOne a`.

## Relabelling by the type A roots

When every root index is \(a\) or its negative, `toTypeA P a hroots` is the equivalence of
the root indices with `TypeARoot 2`. It sends \(a\) to the simple root
`TypeARoot.simple 0` \(=(0,1)\) and the negative of \(a\) to its opposite \((1,0)\)
(`toTypeA_self`, `toTypeA_negIndex_self`). It is an equivalence because
`TypeARankOne.root_eq_positive_or_opposite` shows that these two roots exhaust
`TypeARoot 2`. `toTypeA_negIndex` says that it carries
negatives to opposites, which is the hypothesis of the relabelling constructions.

`typeARootPoint_simple` and `typeARootPoint_opposite_simple` identify the type A root
points of these two roots with \(U(t)\) and \(L(t)\).

The relabelling equivalences `steinbergRelabel` and `torusDefectRelabel` from \(\mathrm{St}\)
and \(\overline{\mathrm{St}}\) to the type A rank-one groups are
`SteinbergGroup.relabelEquiv` and `TorusDefectQuotient.relabelEquiv` along `toTypeA`. Both
presentation data are in the rank-one branch by definition.
`steinbergRelabel_rootGenerator`, `steinbergRelabel_torusDefect` and
`torusDefectRelabel_rootGenerator` record their values on generators and torus defects.

`rootRankOne_typeARootPoint` says that \(\varphi_a\) sends the type A root point of the
relabelled index of \(j\) to \(x_j(t)\). It splits into the cases \(j=a\) and \(j=-a\).
Comparing on generators (`SteinbergGroup.hom_ext`, `TorusDefectQuotient.hom_ext`) gives the
factorizations

- `chevalleySteinbergProjection_eq`: `chevalleySteinbergProjection D M .one` equals
  \(\varphi_a\circ\)`typeASteinbergProjection 1 k`\(\circ\)`steinbergRelabel`;
- `chevalleyTorusDefectProjection_eq`: `chevalleyTorusDefectProjection D M .one` equals
  \(\varphi_a\circ\)`typeATorusQuotientProjection 1 k`\(\circ\)`torusDefectRelabel`.

## The main theorem

Fix \(k\), \(G\), `p`, `D` and `M`. `Finset.card_eq_one` gives the simple root \(a\) with
support \(\{a\}\). Then \(a\) is positive (`RootPairing.Base.isPos_of_mem_support`), and the
root indices are \(a\) and its negative (`eq_or_eq_negIndex`). Since \(G\) is simply
connected, `splitSimplyConnectedCorootSpan` shows that the coroots span the cocharacter
lattice. The fundamental weight `Langlands.RootDatum.fundamentalWeightBasis` at \(a\)
therefore pairs to \(1\) with \(a^\vee\) (`fundamentalWeightBasis_pairing`), and \(\varphi_a\) is injective by
`rootRankOne_injective`. The map of rational points induced by `p.chevalleyIso M` is
injective, being `rationalPoints.mapEquiv` of an isomorphism.

**Presentation.** `pinnedTorusDefectProjection p M .one` is the pinned isomorphism after
`chevalleyTorusDefectProjection D M .one`. By `chevalleyTorusDefectProjection_eq` it is the
composite of four injective maps: the pinned isomorphism, \(\varphi_a\),
`typeATorusQuotientProjection 1 k` (bijective by `typeARankOneSteinbergPresentation`) and
`torusDefectRelabel`. Surjectivity comes from generation by root groups.
`quasiSplitSimplyConnectedRootGenerationStatement_proof` gives
`relativeRootGeneratedSubgroup p.inclusion = ⊤`, because the split maximal torus of the
pinning is a maximal split torus. By `relativeRootGeneratedSubgroup_le_iff` it suffices to
put each point \(y\) of each root group in the range. The relative roots are the roots
(`relativeRoots_eq_roots`), that is, the roots of the indices \(j\) of `p`. The coordinate
equivalence `p.chevalleyRootCoordEquiv M j` writes \(y\) as the point of the Chevalley root
parametrization at some \(s\). Let \(c\) be the sign unit of `steinbergSign j`. The
generator \(x_j(c^{-1}s)\) maps to \(y\) by `pinnedTorusDefectProjection_rootGenerator`,
`pinnedSteinbergRoot_eq_rationalPoint` and `chevalleyRootParametrization_rationalPoint`.

**Kernel.** `typeARankOneMatsumotoKernel k` gives the comparison for
`typeASteinbergProjection 1 k` at the simple type A root. The theorem
`SteinbergGroup.HasMatsumotoKernel.comp_mulEquiv` moves it along `steinbergRelabel`, with
\(\sigma=\)`toTypeA`. The simple root \(a\) goes to `TypeARoot.simple 0`, and
`steinbergRelabel_torusDefect` matches the torus defects. This gives the comparison for
`typeASteinbergProjection 1 k`\(\circ\)`steinbergRelabel` at the set of simple roots of
`p`. By `chevalleySteinbergProjection_eq`, `pinnedSteinbergProjection p M .one` is this map
followed by \(\varphi_a\) and the pinned isomorphism. Both are injective, and
`SteinbergGroup.hasMatsumotoKernel_comp_iff` applied twice gives the conclusion.

**Universality.** The data `chevalleySteinbergData D .one` are in the rank-one branch, and
their indices are exactly \(a\) and its negative, with the negative different from \(a\)
(`negIndex_ne_self`). So `steinbergRankOneUniversal` makes the quotient map
\(\mathrm{St}\to\overline{\mathrm{St}}\) a universal central extension under the field
hypothesis. By `pinnedTorusDefectProjection_comp`, `pinnedSteinbergProjection p M .one` is
this quotient map followed by the bijection of part 1, viewed as `MulEquiv.ofBijective`.
`universal_mulEquiv_comp` says that composing a universal central
extension \(q:E\to G\) with a group isomorphism \(e:G\to G'\) gives a universal central
extension. The composite is central by `IsCentralExtension.postcomp`. For a competing
central extension \(r\), the lift for \(e^{-1}\circ r\) is the lift for \(r\), and
uniqueness transfers the same way.

## Sources

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, AMS (2016),
`steinberg-2016-lectures-chevalley-groups`, SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`. Chapter 6, Theorem
8(b), printed pp. 43–45 (PDF pp. 56–58), presents the rational points in rank one by (A),
(B′) and (C). Chapter 7, Theorem 10, printed pp. 49–51 (PDF pp. 62–64), gives universality.
Steinberg's proof of injectivity uses the Bruhat decomposition. The proof here instead
excludes the nontrivial lower unipotent points from the Chevalley model's Borel subgroup
`C.borelSub k`, inside the faithful matrix representation of the Chevalley model, and uses the
coroot pairing for the diagonal part.

H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*,
Ann. Sci. ENS (4) 2 (1969), `matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`. Corollary 5.11,
printed pp. 30–31 (PDF pp. 31–32), describes the kernel in symplectic type. Matsumoto proves
it for an infinite field \(k\): printed p. 30 recalls this standing hypothesis just before
Theorem 5.10 and Corollary 5.11. Here it is used in rank one, where \(\mathrm{SL}_2\) is the
symplectic group, through the Library theorem `typeARankOneMatsumotoKernel`, which proves the
comparison for every field \(k\), finite fields included. So the kernel part of the
statement proved here holds for every field.
