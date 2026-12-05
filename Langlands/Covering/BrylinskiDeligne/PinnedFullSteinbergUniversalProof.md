# Steinberg's universality theorem for the full pinned Steinberg group: the proof

## Result

The theorem `Langlands.Covering.BrylinskiDeligne.pinnedFullSteinbergUniversal`
proves `Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergUniversalStatement.{w, u}`
for arbitrary universe levels `w` (competing middle groups) and `u` (the
field). The statement is in the module
`Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergStatements`.

Let \(k\) be a field which is infinite, or finite with \(|k|>4\) and, when
some simple root is orthogonal to all other simple roots, \(|k|\ne9\). Let
\(G\) be an affine group scheme over \(k\) with a split pinning `p`, and
assume \(G\) is simply connected. Let `D` be integral Chevalley data on the
based root datum of `p` and `M` a Chevalley model of `D` over \(k\). Then
`pinnedFullSteinbergProjection p M` is a universal central extension for
middle groups in `Type w`. This projection goes from the full Steinberg group
(relations (A), (B) and (B′)) to \(G(k)\). The root system may be reducible
and may have components of rank one.

## Proof

**Lifting over the torus-defect quotient.**
`FullSteinbergGroup.exists_hom_comp_eq_toTorusDefectQuotient D M hfield hq`
states the following. Under the field hypothesis, every central extension
`q : H →* FullTorusDefectQuotient k SD` receives a homomorphism `f` from the
full Steinberg group with `q.comp f = toTorusDefectQuotient SD`. Here `SD`
is `chevalleySteinbergData D .atLeastTwo`. The proof applies the generic
results of [FullSteinbergLifting](FullSteinbergLifting.md) and
[FullSteinbergDiagonal](FullSteinbergDiagonal.md) to the root generators
\(x\) of the full torus-defect quotient, viewed as the root group
`fullTorusRootGroup D M`:

- (A), (B) and (B′) hold by
  `FullTorusDefectQuotient.rootGenerator_satisfiesFullSteinbergRelations`;
  (C) holds by `fullTorusRootGroup_satisfiesTorusRelations`.
- The torus words act through the torus scales by
  `SteinbergRootGroup.torusWord_conj_x` (module
  [SteinbergRootGroupTorus](SteinbergRootGroupTorus.md)), applied to the
  simple Weyl conjugation formula `simpleWeylConj_fullTorusRootGroup D M`.
- The Weyl conjugation hypothesis `hW` is the same formula at \(a=1\), with
  \(\varepsilon\) equal to `SteinbergRootGroup.weylScale D ⟨i, hi⟩ 1 j`.
- The matrix representation is `SteinbergRootGroup.matrixProjection` of the
  root group, and it sends root generators to the signed matrix root elements
  (`SteinbergRootGroup.matrixProjection_x`).

`liftsCommute` gives the commutation of lifts of one root, and
`exists_lift_satisfiesFullSteinbergRelations` gives lifts \(y\) satisfying
(A), (B) and (B′). Then `f` is `FullSteinbergGroup.evaluate SD y`. Its
composite with `q` agrees with `toTorusDefectQuotient SD` on the root
generators (`FullSteinbergGroup.hom_ext`).

**The pinned statement.** In `pinnedFullSteinbergUniversal`:

1. The character lattice of the split torus of `p` is finite free
   (`TorusSurjectionIsogenySection.characterLattice_free_finite`), and the
   root datum of `p` is reduced.
2. By `pinnedFullSteinbergPresentation`, the projection
   `pinnedFullTorusDefectProjection p M` from the full torus-defect quotient
   to \(G(k)\) is bijective; let \(e\) be the resulting isomorphism. By
   `pinnedFullTorusDefectProjection_comp`, `pinnedFullSteinbergProjection p M`
   is \(e\) composed with `toTorusDefectQuotient SD`.
3. `toTorusDefectQuotient SD` is a central extension
   (`FullSteinbergGroup.isCentralExtension_toTorusDefectQuotient`, in
   [FullSteinbergCentralKernel](FullSteinbergCentralKernel.md)), and so is its
   composite with \(e\) (`IsCentralExtension.postcomp`).
4. The full Steinberg group is perfect (`FullSteinbergGroup.isPerfect`, in
   [FullSteinbergCentralLift](FullSteinbergCentralLift.md)). The unit with
   square different from \(1\) comes from `exists_unit_pow_ne_one`.
5. By `IsUniversalCentralExtension.of_exists_lift`, it remains to factor the
   projection through every central extension `q : H →* G(k)` with
   `H : Type w`. Compose `q` with \(e^{-1}\) and apply
   `FullSteinbergGroup.exists_hom_comp_eq_toTorusDefectQuotient`.
   Uniqueness of the factorization follows from perfectness.

## Relation to the source

This is Steinberg's Theorem 10 applied to all irreducible components at
once, in the form for the group defined by (A), (B) and (B′). Steinberg's
universal Chevalley group is replaced by the rational points of a pinned
split simply connected group, and the presentation theorem
`pinnedFullSteinbergPresentation` identifies the two. Steinberg states
Theorem 10 for indecomposable root systems and excludes \(|k|=9\) in rank
one. The hypothesis here excludes \(|k|=9\) exactly when some simple root is
orthogonal to all other simple roots, that is, when some irreducible
component has rank one. The argument does not decompose the root system;
[FullSteinbergDiagonal](FullSteinbergDiagonal.md) explains how the
field hypothesis enters.

## Sources

- Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
  `steinberg-2016-lectures-chevalley-groups`; PDF page = printed page plus 13.
  Chapter 7, facts (i)–(viii) on central extensions, printed pp. 47–48
  (PDF pp. 60–61), and Theorem 10 with its proof, printed pp. 49–51
  (PDF pp. 62–64). Chapter 6, Theorem 8 and Lemmas 36–37, printed pp. 43–44
  (PDF pp. 56–57).
