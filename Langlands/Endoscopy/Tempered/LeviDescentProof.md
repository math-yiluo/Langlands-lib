# Proof: descent of a twisted endoscopic character identity to a twisted Levi

Module `Langlands.Endoscopy.Tempered.LeviDescentProof`. It proves
`leviDescent : LeviDescentStatement.{u, v, uI, uH, uW, w}`, the statement of the module
`Langlands.Endoscopy.Tempered.LeviDescentStatement` (see its Markdown page for the meaning
and the sources: Arthur, *The Endoscopic Classification of Representations*, 2013, §6.6).

The proof uses only two facts about the twisted trace: `Langlands.BaseChange.twistedDistribution`
takes values in `Langlands.HarmonicAnalysis.Distribution`, the complex linear forms on test functions,
so it commutes with finite sums and scalar multiples (`map_sum`, `map_smul`); and the Library
theorem `Langlands.BaseChange.twistedDistribution_external_piTensor` computes the twisted trace
of an external tensor product at a product test as the product of the factor traces.

## Proof

Single related tests (the first conclusion, proved first as an auxiliary fact). Let
`Tr f h`. The Levi transfer hypothesis gives `n`, tests `a l i` and numbers `z l i` with
`ct f = ∑ l, SchwartzBruhat.piTensor (a l)`, `Match i (a l i) (z l i)` and
`S h = ∑ l, ∏ i, z l i`. By the twisted induction hypothesis the twisted trace of `f` is the
twisted distribution of `FiniteTensor.external ρ` with `PiTensorProduct.map B` at `ct f`;
this distribution is linear, so it is the sum over `l` of its values at the product tests
`piTensor (a l)`. The theorem `twistedDistribution_external_piTensor`, applied with the
measures `ν`, the representations `ρ`, their admissibility `hρ`, the endomorphisms `B` and the
tests `a l`, computes each of these as `∏ i, twistedDistribution (ν i) (ρ i) (hρ i) (B i) (a l i)`,
and the factor identities replace each factor by `z l i`. The result is
`∑ l, ∏ i, z l i = S h`.

Combinations. If `f = ∑ k, c k • φ k` with `Tr (φ k) (h k)` and `z = ∑ k, c k * S (h k)`,
linearity of `twistedDistribution μ π hπ A` gives
`twistedDistribution μ π hπ A f = ∑ k, c k * twistedDistribution μ π hπ A (φ k)`, and the
first part replaces each term by `c k * S (h k)`, so the value is `z`.

Totality. If `Tr f h`, then `CombinationMatch Tr S f (S h)` holds with one term: `n = 1`,
coefficient `1`, test `f` and endoscopic test `h`; the two identities `f = ∑ k, 1 • f` and
`∑ k, 1 * S h = S h` over `Fin 1` close by `simp`.
