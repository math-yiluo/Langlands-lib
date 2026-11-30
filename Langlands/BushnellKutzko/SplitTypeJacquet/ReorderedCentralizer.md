# Reordered relative chains and their common coarsening

Module `Langlands.BushnellKutzko.SplitTypeJacquet.ReorderedCentralizer`.

## Chains over the extension viewed over the base field

`E/F` is a finite extension of nonarchimedean local fields acting on `V`, and
`φ : subfieldIntegers F E ≃+* 𝒪[E]` is compatible with the inclusions into `E`.

- `liftValuationChain φ hφ D` views a lattice chain `D` over `𝒪[E]` as a chain over `𝒪[F]`
  (`LatticeChain.transfer` along `φ.symm`, then `PureApproximation.liftChain`).
  `liftValuationChain_normalized`: its stabilizer contains the action of `Eˣ`.
- `centralizerChain_liftValuationChain`: the centralizer chain of the lifted chain is `D`, with
  the lattice and period forms `centralizerChain_liftValuationChain_lattice` and
  `centralizerChain_liftValuationChain_period`.
- `period_eq_ramification_mul_centralizerPeriod`: for a chain `L` over `𝒪[F]` normalized by
  `Eˣ`, `L.period = e(E/F) * (centralizerChain φ hφ L hL).period`.

## Reordering and coarsening

Let `L` be a chain over `𝒪[F]` normalized by `Eˣ`, with centralizer chain `C`, bases `b i` of
the layers of `C`, a uniformizer `ϖ` of `𝒪[E]` and a permutation `σ` of the layer indices.

- `reorderedLift` is `liftValuationChain` of `reorderedChain C b hϖ σ`: the chain over `𝒪[F]`
  whose relative jumps are those of `L` reordered by `σ`. `reorderedLift_normalized`,
  `centralizerChain_reorderedLift`.
- `commonCoarsening` is `liftValuationChain` of the coarsening of `C` that keeps the lattices
  of index a multiple of the period of `C`. `commonCoarsening_normalized`;
  `commonCoarsening_centralizerPeriod`: its centralizer chain has period one.
- `commonCoarsening_lattice` and `commonCoarsening_lattice_reordered`: its `i`-th lattice is
  the lattice of index `i * C.period` of `L`, and also of `reorderedLift`.
- `commonCoarsening_unitBounds` and `commonCoarsening_reordered_unitBounds`: for `L' = L` and
  for `L' = reorderedLift`, `U(L') ≤ U(commonCoarsening)` and `U¹(commonCoarsening) ≤ U¹(L')`.
  Both follow from `LatticeChain.unitFiltration_coarsen_bounds`.

The module `SubfieldPeriodOneCoarsening` proves the existence of a coarsening of relative
period one for a single chain. Here the coarsening is given explicitly so that the original
chain and the reordered chain share it.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993). Lattice chains normalized by `Eˣ`, their relative chains over `𝔬_E` and the period
relation are in §1.2, (1.2.1)–(1.2.4), printed pp. 24–25 (PDF pp. 36–37).

The proof of (8.3.3) chooses a maximal `𝔬_E`-order `𝔅_M` containing `𝔅` (printed p. 292, PDF
p. 304). The centralizer chain of `commonCoarsening` is an explicit such choice: its relative
period is one, and its lattices are the translates of the lattice of index zero of `L`.
`commonCoarsening` itself is the associated chain over `𝔬_F`. The book makes no specific choice
of `𝔅_M`; the choice here is made so that the same chain also coarsens `reorderedLift`.

`reorderedLift` realizes at the level of lattice chains the permutation of the relative jumps
underlying (8.3.4), printed p. 291 (PDF p. 303). The book proves (8.3.4) on printed p. 297
(PDF p. 309) one adjacent transposition at a time: it deletes one lattice from each period of
the relative chain, obtaining an overorder of relative period `e - 1`, and applies the
comparison (8.3.5) through a hereditary overorder `𝔅' ⊇ 𝔅` (statement printed p. 292, proof
printed p. 296, PDF p. 308). That intermediate order is in general different from the
period-one coarsening of this module, which serves an arbitrary permutation in one step. The
derivation here is internal to the Library: it combines the scalar restriction of §1.2 with
the reordered chain of the module `ReorderedChain` and with
`LatticeChain.unitFiltration_coarsen_bounds`.
