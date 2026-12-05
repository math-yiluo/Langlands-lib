# Matsumoto's kernel theorem for pinned groups of rank at least two

The module `Langlands.Covering.BrylinskiDeligne.PinnedHigherRankMatsumotoKernelProof` proves
`pinnedHigherRankMatsumotoKernel : PinnedHigherRankMatsumotoKernelStatement.{u}`.

## The statement

Let \(k\) be an infinite field and \(G\) an affine group scheme over \(\operatorname{Spec} k\)
with a split pinning \(p\). Assume \(G\) is simply connected and the Cartan matrix of the
pinning base is indecomposable with at least two simple roots. Fix a Chevalley model \(M\),
and let \(\pi\) be the pinned Steinberg projection `pinnedSteinbergProjection p M .atLeastTwo`.
Then \(\ker\pi\) is central. Moreover, one multiplicative equivalence from the symbol group
onto \(\ker\pi\) sends every symbol \(\{a,b\}\) to the torus defect
\(h_\alpha(a)h_\alpha(b)h_\alpha(ab)^{-1}\) at every long simple root \(\alpha\)
(`SteinbergGroup.HasMatsumotoKernel`). The symbol group is `SymplecticSteinbergK2 k` when the
Cartan matrix is of type \(C_n\), \(n\ge 2\), and Milnor's \(K_2(k)\) (`MilnorK2.symbol k`)
otherwise. This is Matsumoto's Corollary 5.11 in rank at least two.

## The proof

The theorem is `pinnedHigherRankMatsumotoKernel_of_extension` of
[PinnedMatsumotoKernelFromExtension](PinnedMatsumotoKernelFromExtension.md), applied to three
Library theorems:

- `pinnedHigherRankSteinbergUniversal.{u, u}` proves `PinnedHigherRankSteinbergUniversalStatement`:
  the pinned Steinberg projection is a universal central extension (Steinberg, Lectures,
  Chapter 7, Theorem 10);
- `pinnedHigherRankSteinbergPresentation.{u}` proves
  `PinnedHigherRankSteinbergPresentationStatement`: the projection from the torus-defect quotient
  of the Steinberg group to the rational points is bijective (Steinberg, Lectures, Chapter 6,
  Theorem 8);
- `pinnedHigherRankMatsumotoExtension.{u, u}` of
  [PinnedHigherRankMatsumotoExtensionProof](PinnedHigherRankMatsumotoExtensionProof.md) proves
  `PinnedHigherRankMatsumotoExtensionStatement`: every Steinberg cocycle
  (every Steinberg symbol outside symplectic type) is realized by a central extension of the
  rational points (the surjective half of Matsumoto's Theorem 5.10).

## Sources

- H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*,
  Ann. Sci. École Norm. Sup. (4) 2 (1969), registered as
  `matsumoto-1969-sous-groupes-arithmetiques` (SHA-256
  `4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`): Theorem 5.10 and
  Corollary 5.11 on printed pp. 30–31.
- R. Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
  `steinberg-2016-lectures-chevalley-groups` (SHA-256
  `e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`): Chapter 6, Theorem 8
  (printed pp. 43–45) and Chapter 7, Theorem 10 (printed pp. 49–51).
