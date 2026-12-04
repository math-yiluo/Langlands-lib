# Steinberg's universality theorem for pinned groups in rank at least two: the proof

## Result

The theorem `Langlands.Covering.BrylinskiDeligne.pinnedHigherRankSteinbergUniversal`
proves
`Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergUniversalStatement.{w, u}`.
It holds for arbitrary universe levels `w` of the competing middle groups and
`u` of the field, with no further hypothesis. The statement is in the module
`Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergUniversalStatement`.

Let \(k\) be a field that is infinite or has more than four elements. Let
\(G\) be an affine group scheme over \(k\) with a split pinning `p`. Assume
that \(G\) is simply connected, that the Cartan matrix of the pinning base is
indecomposable, and that there are at least two simple roots. Let `D` be
integral Chevalley data on the based root datum of `p` and `M` a Chevalley
model for `D` over \(k\). Then `pinnedSteinbergProjection p M .atLeastTwo`,
from the Steinberg group presented by (A) and (B) onto \(G(k)\), is a
universal central extension for middle groups in `Type w`.

## Proof

The proof uses the modules
[HigherRankSteinbergOrderedProducts](HigherRankSteinbergOrderedProducts.md),
[HigherRankSteinbergRootGeometry](HigherRankSteinbergRootGeometry.md),
[HigherRankSteinbergCentralKernel](HigherRankSteinbergCentralKernel.md),
[HigherRankSteinbergTypeB2](HigherRankSteinbergTypeB2.md) and
[HigherRankSteinbergLifting](HigherRankSteinbergLifting.md) in the namespace
`Langlands.Covering.BrylinskiDeligne.HigherRankSteinberg`. It also uses the
proof of Steinberg's presentation,
`Langlands.Covering.BrylinskiDeligne.pinnedHigherRankSteinbergPresentation`.

**Setup.** As in the proof of the presentation theorem, the character lattice
of the split torus of `p` is finite free
(`TorusSurjectionIsogenySection.characterLattice_free_finite`), the root datum
of `p` is reduced, and the hypothesis `2 ≤ p.base.support.card` makes the set
of simple roots nontrivial.

**Reduction to the torus-defect quotient.** By
`pinnedHigherRankSteinbergPresentation`, the projection
`pinnedTorusDefectProjection p M .atLeastTwo` from the torus-defect quotient
to \(G(k)\) is bijective; let \(e\) be the resulting isomorphism. By
`pinnedTorusDefectProjection_comp`, the pinned Steinberg projection is \(e\)
composed with the projection `toQuot D` of the Steinberg group onto the
torus-defect quotient.

**Central extension and perfectness.** `toQuot D` is surjective
(`SteinbergGroup.toTorusDefectQuotient_surjective`), and its kernel is
central (`ker_toQuot_le_center`). So `toQuot D` is a central extension, and
so is its composite with \(e\) (`IsCentralExtension.postcomp`). The Steinberg
group is perfect (`isPerfect`, using the field-size hypothesis).

**Universality.** By `IsUniversalCentralExtension.of_exists_lift`, it suffices
that every central extension `q : H →* G(k)`, with `H : Type w`, receives a
homomorphism `f` from the Steinberg group with `q.comp f` equal to the pinned
projection. Composing `q` with \(e^{-1}\) gives a central extension of the
torus-defect quotient. `exists_hom_comp_eq_toQuot` provides `f` with
\(e^{-1}\circ q\circ f=\) `toQuot D`, hence \(q\circ f=e\circ\) `toQuot D`.
Uniqueness of `f` comes with `of_exists_lift` from perfectness
(`IsCentralExtension.hom_eq_of_comp_eq`).

## Relation to the source

This is Steinberg's Theorem 10 in rank at least two. Steinberg's universal
Chevalley group, defined by (A), (B) and (C), is replaced by the rational
points of a pinned split simply connected group; the presentation theorem
identifies the two. Steinberg reduces universality to the lifting of the
relations (A) and (B) to central extensions, using his general facts on
central extensions. The Lean proof does the same through
`IsUniversalCentralExtension.of_exists_lift`. The lifting itself, steps
(1)–(8), is in [HigherRankSteinbergLifting](HigherRankSteinbergLifting.md),
which also records where the Lean route differs from Steinberg's. The
hypothesis \(|k|>4\) enters through perfectness and through the choice of
units in steps (6a) and (6b). Steinberg's exclusion of \(|k|=9\) concerns
only rank one and does not appear here.

## Sources

- Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
  `steinberg-2016-lectures-chevalley-groups`; PDF page = printed page plus 13.
  Chapter 7, the facts (i)–(x) on central extensions, printed pp. 47–49 (PDF
  pp. 60–62), and Theorem 10 with its proof, printed pp. 49–51 (PDF
  pp. 62–64). Chapter 6, Theorem 8 and Lemmas 36–37, printed pp. 43–44 (PDF
  pp. 56–57).
