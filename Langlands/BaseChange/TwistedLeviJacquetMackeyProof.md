# Proof of the Mackey relations on the proper twisted induction span of a Levi product

`Langlands.BaseChange.TwistedLeviPaleyWiener.twistedLeviJacquetMackey` proves
`Langlands.BaseChange.TwistedLeviPaleyWiener.TwistedLeviJacquetMackeyStatement.{u, v, z}`
(module `Langlands.BaseChange.TwistedLeviJacquetMackeyStatement`), with the field universe `u`,
the extension universe `v` and the carrier universe `z` independent and no added hypothesis.
[Statement](TwistedLeviJacquetMackeyStatement.md)

## The result

Let `F` be a characteristic-zero nonarchimedean local field and `E/F` a cyclic extension of
degree `l` with generator `σ`, acting entrywise on matrices. Let `B` be a block shape of `n` with
Levi product `M_B = ∏ᵢ GL_{Bᵢ}(E)`. Take Haar measures on all Levi products, induction transfers
`CT C`, and relative Jacquet transfers `L C` for the proper refinements `C` of `B`. Then the
descent operators `T C : x ↦ x ∘ₗ (L C ∘ₗ CT C)` on twisted distributions of `M_B` have four
properties:

- they preserve the proper twisted induction span `leviProperInducedSpan σ B μ`;
- each `T C` acts on the piece induced from a proper refinement `D` by a scalar `a C D`, modulo
  the pieces induced from proper refinements with strictly more blocks than `D`;
- the diagonal scalar `a C C` is nonzero;
- each product `T C * T D` lies in the linear span of the operators `T C'`.

This is Rogawski (1988), Lemma 8.2 and §9, stated in the unnormalized conventions of
`leviProperInducedSpan`, `IsLeviInductionTransfer` and `IsLeviJacquetTransfer`.

## The proof

The proof composes two results.

- `twistedLeviJacquetMackeyReduction` (module
  `Langlands.BaseChange.TwistedLeviJacquetMackeyReduction`) proves that
  `TwistedLeviAssociatedInductionStatement` at carrier universe `z` and at carrier universe
  `max v z` implies `TwistedLeviJacquetMackeyStatement.{u, v, z}`. In Rogawski's proof of
  Lemma 8.2, the geometric lemma with the twisting operator (his Lemma 8.1, after
  Bernstein–Zelevinsky (1977), Geometrical Lemma 2.12) expands each `T C` on an induced
  distribution as a sum of induced traces of relative Jacquet modules. The associated-Levi
  identity identifies the terms. The count of §9, following Bernstein–Deligne–Kazhdan (1986),
  §5.4 Corollary and §5.5, gives the triangularity, the nonzero diagonal and the closure under
  composition. The identity is needed at the larger universe `max v z` because the composition
  relation applies the geometric expansion to a relative induced representation, which is
  realized on functions on a Levi product.
- `twistedLeviAssociatedInduction` (module
  `Langlands.BaseChange.TwistedLeviAssociatedInductionProof`) proves
  `TwistedLeviAssociatedInductionStatement` in all universes. This is the twisted form of
  Bernstein–Deligne–Kazhdan (1986), §5.4, Lemma (iii): normalized inductions to `M_B` from two
  Weyl-associated refinements have the same twisted distribution, with the same underlying
  coefficient operator.

The theorem applies the first result to the instances
`twistedLeviAssociatedInduction.{u, v, z}` and `twistedLeviAssociatedInduction.{u, v, max v z}`.

## Sources

- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*, Trans. Amer. Math. Soc. 309
  (1988), Lemma 8.2 and its proof, §9 (printed pp. 222–223).
- J. Bernstein, P. Deligne, D. Kazhdan, *Trace Paley–Wiener theorem for reductive p-adic
  groups*, J. Analyse Math. 47 (1986), §5.4 Lemma and Corollary, §5.5 (printed pp. 189–190).
- I. N. Bernstein, A. V. Zelevinsky, *Induced representations of reductive p-adic groups. I*,
  Ann. Sci. École Norm. Sup. 10 (1977), 2.11–2.12.
