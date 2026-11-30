# Maximal compact subgroups meet every connected component of `G(F_∞)`

`Langlands.Global.InfiniteAdelicCompactComponentCoverageStatement` is the proposition
that, for a connected reductive group `G` over a number field `F`, every maximal
compact subgroup of the archimedean point group `G(F_∞)` meets every connected
component of `G(F_∞)`.

## Setting

- `F` is a number field and `G` a group scheme over `Spec F` with
  `Langlands.GroupScheme.IsConnectedReductive G`: smooth, affine over `Spec F`,
  connected, with trivial geometric unipotent radical.
- `InfiniteAdelicGroupPoints F G` is the group of points of `G` with coefficients in
  `NumberField.InfiniteAdeleRing F`, the product `F_∞ = ∏_{v | ∞} F_v` of the
  archimedean completions; its group structure is the one of morphisms into the group
  object `G`. Its topology is `InfiniteAdelicGroupPoints.topologicalSpace`, the
  topology in which evaluation of global functions is continuous; for affine `G` it
  is the usual topology of `∏_{v | ∞} G(F_v)`.
- `CompactIwasawa.IsMaximalCompact K` says that `K` is a compact subgroup of
  `G(F_∞)` that is equal to every compact subgroup containing it.

## Conclusion

For every maximal compact subgroup `K` of `G(F_∞)` and every `g` in `G(F_∞)` there is
`k` in `K` such that `g` lies in the connected component `connectedComponent k` of `k`.
Since left translation by `k` is a homeomorphism, `connectedComponent k` is
`k G(F_∞)⁰`, so the conclusion says `G(F_∞) = K G(F_∞)⁰`.

## Source and derivation

The archimedean point group is the product of the groups `G(F_v)` over the infinite
places, and a maximal compact subgroup of the product is the product of its
projections, each of which is maximal compact. At a complex place `G(ℂ)` is connected,
because `G` is connected. At a real place `G(ℝ)` is a real reductive group with
finitely many connected components. Borel, *Lie Groups and Linear Algebraic Groups, I.
Complex and Real Groups* (lecture notes, 2000–2001), §6.7, printed p. 47 (PDF p. 47):
such a group has maximal compact subgroups, all conjugate under the identity
component, and a Cartan decomposition `G = K · P` with `P = exp 𝔭` connected. A
conjugate of `K` by an element of the identity component meets the same components as
`K`, so every maximal compact subgroup meets every component.

Wallach, *Real Reductive Groups I* (1988), Lemma 2.1.5, printed p. 44 (PDF p. 64),
gives the same decomposition in his setting: for an open subgroup `G₀` of the real
points of a self-adjoint linear algebraic group and `K₀ = G₀ ∩ O(n)`, the map
`K₀ × 𝔭 → G₀`, `(k, X) ↦ k exp X`, is a surjective diffeomorphism, and `𝔭` is
connected. His Theorems 3.4.11–3.4.12, printed pp. 85–86 (PDF pp. 105–106), relate an
admissible Hilbert representation to its `(𝔤, K)`-module, and Getz and Hahn, *An
Introduction to Automorphic Representations* (2024), quote them as Theorems
4.4.9–4.4.10, printed p. 119 (PDF p. 134), for the archimedean components of
automorphic representations of connected reductive groups. Passing from the
identity component to all of `G(F_∞)` in that correspondence uses the decomposition
`G(F_∞) = K_∞ G(F_∞)⁰` stated here.

For `G = GL_n` and the standard orthogonal and unitary compact subgroup, the Library
proves the corresponding coverage as `Langlands.Global.ArchimedeanGL.compactComponentCoverage`.

Registered sources: `borel-lie-groups-linear-algebraic-groups-2000`, SHA-256
`784f2fc696cc43c5e4375b8d1414439cce180a7273caa620aa27a9c4d8d1809c`;
`wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`;
`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
