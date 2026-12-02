# The Steinberg projection on Chevalley points and on a pinned split group

This module builds Steinberg presentation data from integral Chevalley data. It then shows
that the signed root points of a Chevalley group over a field satisfy the relations, and
transports the resulting projection to the rational points of a supplied split pinning. All
declarations are in `Langlands.Covering.BrylinskiDeligne`.

## Source

Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
`steinberg-2016-lectures-chevalley-groups` (PDF SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`).

- Chapter 3, Lemma 15 and its corollary (printed pp. 19–20, PDF pp. 32–33): the ordered
  commutator formula \((x_\alpha(t),x_\beta(u))=\prod x_{i\alpha+j\beta}(c_{ij}t^iu^j)\) for
  \(\alpha+\beta\ne0\), with integers \(c_{ij}\) that depend on the chosen order.
  Steinberg's commutator \((A,B)=ABA^{-1}B^{-1}\) is Mathlib's `⁅A, B⁆`.
- Chapter 3, Lemma 19 (printed p. 22, PDF p. 35): the words \(w_\alpha(t)\) and
  \(h_\alpha(t)\).
- Chapter 6, relations (A), (B), (B′), (C) and Theorem 8 (printed p. 43, PDF p. 56): for
  an orthogonally indecomposable root system \(\Sigma\), the presentation by (A) and (B)
  in rank at least two and by (A) and (B′) in rank one, and the homomorphism \(\pi\) with
  \(\pi(x_\alpha(t))=x_\alpha(t)\) from the presented group to the universal Chevalley group
  of \(\Sigma\) over \(k\).
- Chapter 3, printed p. 30 (PDF p. 43): the universal Chevalley group is the Chevalley group
  of the weight lattice, for example \(\mathrm{SL}_{l+1}\) in type \(A_l\).

## Presentation data from Chevalley data

Let `D : ChevalleyLieData P b` be integral Chevalley data on a finite reduced root datum
\(P\) with base \(b\). The module `Langlands.GroupScheme.SplitExistence.SteinbergPoints`
gives an integral sign \(\epsilon_j=\pm1\) for every root index (`steinbergSign`). It equals
\(1\) on the simple roots and on their negatives (`steinbergSign_simple`,
`steinbergSign_opposite_simple`). The signed root point is
\(x_j(t)=\) `rootPt j` evaluated at \(\epsilon_jt\) (`ChevGroup.steinbergX`), and in these
coordinates the rank-one homomorphism at \(j\) sends the upper and lower unipotent matrices
with entry \(t\) to \(x_j(t)\) and \(x_{-j}(t)\).

`chevalleySteinbergData D r` is the `SteinbergPresentationData` on the root indices with
the following fields.

- The rank branch is the argument `r`.
- The opposite of \(\alpha\) is `negIndex P α`, the index of \(-\alpha\).
  `root_ne_neg_root_of_ne_negIndex` turns \(\beta\ne-\alpha\) as indices into
  \(\alpha\ne-\beta\) as roots.
- For \(\beta\ne-\alpha\), the ordered commutator terms are the integral Chevalley terms
  `D.rescaledCommutatorTerms α β _ steinbergSign`, converted by
  `chevalleySteinbergCommTerm`. That conversion keeps the root, the two positive exponents
  and the coefficient, and `chevalleySteinbergCommTerm_parameter` records that the
  parameter \(c\,t^iu^j\) is unchanged. The rescaled coefficient of a term with root
  \(\gamma=i\alpha+j\beta\) is \(\epsilon_\gamma^{-1}\epsilon_\alpha^i\epsilon_\beta^jc\),
  where \(c\) is the coefficient of the raw root points. This is Steinberg's \(c_{ij}\) in
  the signed coordinates.

## Relations on the points of a Chevalley group

For `M : D.toChevalleyData.ChevGroup k` over a field \(k\), consider the family
\(x_j(t)=\) `M.steinbergX j t` in the group of rational points.

- `chevalleySteinbergData_weylWord` identifies the Weyl word with `M.steinbergW`.
  `chevalleySteinbergData_torusWord` identifies the torus word
  \(w_\alpha(a)w_\alpha(-1)\) with the coroot point `M.corootPt α a`, by
  `steinbergH_eq_corootPt`.
- (A) is `steinbergX_add`.
- (B) is `chevalleySteinbergData_commutator`. It is the Library theorem
  `ChevalleyLieData.rescaledRootPt_commutator` for the signs \(\epsilon\), since
  `steinbergX` is `rescaledRootPt` for these signs by definition.
- (B′) is `chevalleySteinbergData_rankOne`, from `steinbergW_conj` and
  \(a^{-2}=(a^{-1})^2\).
- (C) is `chevalleySteinbergData_satisfiesTorusRelations`. It holds because the coroot point
  is multiplicative in \(a\) (`corootPt_mul`).

Since (B) and (B′) both hold in \(M(k)\),
`chevalleySteinbergData_satisfiesSteinbergRelations` holds in either rank branch.
Steinberg's Theorem 8 chooses the branch by the rank of an orthogonally indecomposable root
system, and the homomorphism exists for either choice. Evaluation on generators gives:

- `chevalleySteinbergProjection D M r`, from `SteinbergGroup k (chevalleySteinbergData D r)`
  to the rational points of `M.H`;
- `chevalleyTorusDefectProjection D M r`, from the torus-defect quotient.

Both send each root generator to `M.steinbergX` and each torus word to the coroot point
(`chevalleySteinbergProjection_rootGenerator`, `chevalleySteinbergProjection_torusWord`,
`chevalleyTorusDefectProjection_rootGenerator`, `chevalleyTorusDefectProjection_torusWord`).
The first is the second composed with the quotient map
(`chevalleyTorusDefectProjection_comp`).

Steinberg's \(\pi\) uses the same rule \(x_\alpha(t)\mapsto x_\alpha(t)\) for a single target: the
universal Chevalley group of an orthogonally indecomposable root system \(\Sigma\), with the
branch that Theorem 8 selects by the rank of \(\Sigma\). Take \(M\) of that universal type,
\(r\) that branch and signed coordinates equal to Steinberg's \(x_\alpha\). Then
`chevalleySteinbergProjection D M r` is the generator evaluation denoted \(\pi\) in
Chapter 6, with values in the points of the model. The definitions above apply the same rule to
every finite reduced root datum, every Chevalley model and both branches. Their target \(M(k)\)
can then be larger than the subgroup generated by the root points: in the split group
\(\mathrm{GL}_2\), every root point has determinant one.

## Transport to a supplied split pinning

Let \(p\) be a `SplitPinning` of a group scheme \(G\) over \(k\) with affine structure map.
Let \(D\) be Chevalley data on its based root datum and \(M\) a Chevalley group for \(D\)
over \(k\). The Library's `SplitPinning.chevalleyIso p M` is a pinned isomorphism from the
pinning of \(M\) to \(p\). It uses the same root indices, identifies the tori with the
prescribed lattice maps and carries the simple Lie vectors to those of \(p\). The model
chosen by the Library is `p.chevalleyLieData` with `p.chevalleyGroup`, and any other model
may be used.

- `pinnedSteinbergRoot p M a t` is the image of `M.steinbergX a t` under the group
  isomorphism, and it is additive in \(t\) (`pinnedSteinbergRoot_add`).
- `pinnedSteinbergRoot_eq_rationalPoint` writes it as the rational point of the transported
  root map `p.chevalleyRootParametrization M a` at \(\epsilon_at\).
- On a simple root \(a\), `pinnedSteinbergRoot_simple` shows that it is the rational point
  of any `NormalizedRootParametrization` of \(a\) at \(t\). This is the root map determined
  by the pinning, by `chevalleyRootParametrization_eq_normalized`. So on simple roots the
  signed root points depend only on \(p\).
- `pinnedSteinbergProjection p M r` and `pinnedTorusDefectProjection p M r` are the two
  projections above, followed by the isomorphism on rational points. They send each root
  generator to `pinnedSteinbergRoot`, and the first factors through the second
  (`pinnedTorusDefectProjection_comp`).
- `chevalleyIso_map_corootPt` shows that the isomorphism carries the coroot point
  `M.corootPt a c` to the actual coroot `p.corootHom a` evaluated at the \(k\)-point \(c\)
  of \(\mathbb G_m\). The proof combines `corootPt_eq_eval` in the model with
  `chevalleyIso_coroot_apply`.
- So both projections send the torus word \(h_a(c)\) to that point
  (`pinnedSteinbergProjection_torusWord`, `pinnedTorusDefectProjection_torusWord`).

The module defines these homomorphisms and proves the relations they need. It contains no
statement about their kernels or images.
