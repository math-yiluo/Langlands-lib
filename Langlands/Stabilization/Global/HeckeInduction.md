# Lower-degree induction in the preliminary comparison

`HeckeInductionStatement` gives the induction step for the proper terms in Arthur, *The endoscopic classification of representations*, §3.4, pp. 146–150, especially the proof of Corollary 3.4.3 and the first step of Proposition 3.4.1. For the unitary case see Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, Proposition 4.3.4, pp. 95–97, (4.3.19)–(4.3.23). The comparison lemma is numbered as in `HeckeComparison`. The unitary embedding remains part of the data.

## Induction hypotheses

`HeckeRanks` lists simple data by the degree of the ambient standard representation. A `HeckeSimple` includes a group, the transfer to that ambient stage, its local symmetries, invariant and stable class expansions, the actual ordinary discrete spectrum and the ambient parameter labels. `R.Below N` asks for the following two properties of each listed datum of degree $n<N$ at nonnegative radii outside the simultaneous parameter image.

* `Supported` says that both **summed** components vanish on symmetric tests. In particular it does not separate classes inside an outer-automorphism fibre.
* `Exhaustive` says that the corresponding set of isotypic parts of the ordinary discrete spectrum is empty.

The embeddings supply the class maps in both properties. The spectrum uses `HeckeDiscrete.parts`, including all admissible levels. The induction assumption imposes neither property at degree $N$.

## Proper terms

A `HeckeLower` specifies a member of the family in strictly smaller degree, a label there and the relabelling needed for the standard embedding. `HeckeRelabel` acts on the cuspidal classes of each rank and commutes with duality. It leaves the Arthur factor fixed. It can be the identity if the embedding has already incorporated the twist. For a unitary group the involution is conjugate duality. A lower label is usable when its stable component has a nonzero symmetric evaluation or when its discrete fibre is nonempty. The first conclusion supplies a nonempty set of transported parameters of that label and verifies their degree and self-duality.

In `ProductSource` the two stable factors are nonzero, their degrees sum to $N$, and the local direct-sum formulas hold for every pair of transported parameters. The two radii are those of the respective factors. Their joint standard coordinates determine the ambient radius by the single projection of `HeckeBlocks`. In `LeviSource` the GL block has positive degree and comes with its dual. The residual part is either empty or comes from a nonempty lower discrete fibre. `HeckeLevi.Sources` is the factorization input for a nonempty selection in the actual induced family at a level. The GL classification and the local identifications in the standard embeddings belong to the classification and endoscopy programmes. The selection and normalized induction formulas belong to the trace formula programme.

The statement passes from these sources to `ProductBlocks` and `LeviBlocks`. Under `HeckeBlocksStatement` and separation in the standard coordinates, both sources are excluded outside the simultaneous image. Consequently the proper selections are empty under `Sources`. This step precedes any same-degree vanishing of coefficients. It requires separate factorization inputs for the proper terms and gives no conclusion about a datum of degree $N$ paired with a degree-zero factor.
