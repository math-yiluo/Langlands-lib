# Universality of the pinned Steinberg projection in rank at least two

`Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergUniversalStatement`
states the rank-at-least-two case of Steinberg's Theorem 10 for an affine group
scheme \(G\) over a field \(k\) with split pinning \(p\). The rank bound
`2 ≤ p.base.support.card` counts the simple roots. The based Cartan matrix is
indecomposable, which expresses orthogonal indecomposability of the root
system. A block decomposition would partition the simple roots into nonempty
orthogonal parts.

The hypothesis `Infinite k ∨ 4 < Nat.card k` admits every infinite field and
every finite field with more than four elements. For example, the rank-at-least-two
argument on printed p. 50 uses this bound to choose \(v\in k\) with
\(v(1-v)(1-v+v^2)\ne 0\). The theorem's extra exclusion of the field of order
nine applies only in rank one, so this statement includes fields of order nine.

For each Chevalley Lie datum on the based root datum of \(p\) and each
Chevalley model \(M\) over \(k\) for those data, the proposition concerns
`pinnedSteinbergProjection p M .atLeastTwo`. Its source has root additivity
(A) and the ordered Chevalley commutator relations (B) for pairs of
nonopposite roots. The map evaluates the signed root generators in the
Chevalley model and transports the resulting points to \(G(k)\) via
`p.chevalleyIso M`. See [ChevalleySteinbergProjection](ChevalleySteinbergProjection.md).

The hypothesis `IsSimplyConnected G` gives the simply connected root datum of
Steinberg's universal Chevalley group. Its character lattice is the full
weight lattice, dual to the lattice with the simple coroots as a basis.
Steinberg's Theorem 8(b) presents that group by adding the torus
multiplicativity relation (C) to (A) and (B).
`pinnedTorusDefectProjection_comp` gives the factorization through the
quotient adding (C). The proposition that this quotient maps bijectively
onto \(G(k)\) is stated in
[PinnedHigherRankSteinbergPresentationStatement](PinnedHigherRankSteinbergPresentationStatement.md).

`IsUniversalCentralExtension.{w}` asserts that the projection is surjective
with central kernel. For every central extension \(q\colon H\to G(k)\) with
middle group \(H\) in `Type w`, it asserts that there is a unique homomorphism
from the Steinberg group to \(H\) whose composite with \(q\) is the pinned
projection. The universe `w` is independent of the universe of the field and
the pinning.

## Source

Robert Steinberg, *Lectures on Chevalley Groups*, University Lecture Series
66, AMS 2016, Chapter 7, Theorem 10 and its proof, printed pp. 49–51 (PDF
pp. 62–64). For the presentation and lattice of the universal Chevalley group,
see Chapter 6, Theorem 8(b), printed pp. 43–45 (PDF pp. 56–58), and Chapter 3,
Lemmas 27–28 and the definition of the universal group, printed pp. 29–30
(PDF pp. 42–43). The registered source is
`steinberg-2016-lectures-chevalley-groups`, SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
