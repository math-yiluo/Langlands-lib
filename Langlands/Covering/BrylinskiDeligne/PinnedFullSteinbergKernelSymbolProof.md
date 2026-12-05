# The kernel symbol of the full pinned Steinberg group

The module `Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergKernelSymbolProof` proves
`Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergKernelSymbolStatement` as the theorem

```
theorem pinnedFullSteinbergKernelSymbol : PinnedFullSteinbergKernelSymbolStatement.{u}
```

with no hypothesis beyond those of the statement.

## Result

Let `k` be any field, `G` a simply connected group scheme over `k` with a split pinning `p`, `M`
a Chevalley model of the pinned root datum and `Q` a Weyl-invariant integral quadratic form on
the cocharacters of the pinned torus. There is a homomorphism `φ` from the kernel of the
projection of the full Steinberg group (relations (A), (B), (B′)) onto the rational points of
`G` to Milnor `K₂ k` with

  `φ (d_α(a, b)) = {a, b} ^ Q(α^∨)`

for every root `α` and all units `a, b`, where `d_α(a, b) = h_α(a) h_α(b) h_α(ab)⁻¹` is the
torus defect. The root system may be reducible, may have components of rank one, and may be
empty.

## Proof

The proof is one application of the conditional theorem
`PinnedFullSteinbergKernelSymbol.pinnedFullSteinbergKernelSymbol_of`
([`PinnedFullSteinbergKernelSymbolReduction`](PinnedFullSteinbergKernelSymbolReduction.md)),
which derives the statement from four propositions. Each is a theorem of the Library, used at
universe `u` for both the field and the competing middle groups:

- `pinnedRankOneSteinberg : PinnedRankOneSteinbergStatement` (module
  `PinnedRankOneSteinbergProof`): presentation, Matsumoto's kernel and universality in rank one.
- `pinnedHigherRankMatsumotoKernel : PinnedHigherRankMatsumotoKernelStatement` (module
  `PinnedHigherRankMatsumotoKernelProof`): Matsumoto's kernel theorem in rank at least two over
  infinite fields.
- `pinnedHigherRankSteinbergUniversal : PinnedHigherRankSteinbergUniversalStatement` (module
  `PinnedHigherRankSteinbergUniversalProof`): universality in rank at least two.
- `pinnedFullSteinbergUniversal : PinnedFullSteinbergUniversalStatement` (module
  `PinnedFullSteinbergUniversalProof`): universality of the full Steinberg projection.

The reduction treats finite fields by the triviality of Milnor `K₂` of a finite field, and over
an infinite field builds `φ` as the product over the almost-simple factors of `G` of
homomorphisms transferred from the Steinberg groups of the factors; its Markdown page describes
the construction.

## Sources

Brylinski and Deligne, *Central extensions of reductive groups by K₂*, Publ. Math. IHÉS 94
(2001), §11.1, (11.1.4)–(11.1.5), printed p. 73 (registered as
`brylinski-deligne-2001-central-extensions`): the Steinberg cocycle `Q(α^∨){a, b}` on the torus
of a root. H. Matsumoto, Ann. Sci. École Norm. Sup. (4) 2 (1969), Corollary 5.11, printed
pp. 30–31 (registered as `matsumoto-1969-sous-groupes-arithmetiques`), for an irreducible root
system over an infinite field.
