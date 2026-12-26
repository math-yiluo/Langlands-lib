# Connected comparison from covers of the discrete levels

`HeckeCoversStatement` derives the connected comparison on one component of a global $K$-group from the spectral covers in `Ordinary.Spectral.LevelElimination` and Hecke transfer data. The target is Arthur, *The Endoscopic Classification of Representations*, §3.2, pp. 134–135, (3.2.3), with the extension by zero of p. 135 and the central datum of §3.1, p. 122. The specialization along embeddings uses §3.3, p. 144, Corollary 3.3.2, (3.3.15). For the unitary applications see Mok, arXiv:1206.0882v5, §4.3, pp. 93–94, (4.3.10)–(4.3.14) and (4.3.16)–(4.3.17).

## Hypotheses

Fix an ordinary diagram $A$, its Hecke diagram $D$ and a system of spectral parameters and radii $P,R$. The component chart identifies the ordinary twist, central subgroup and character and requires a lift of the restricted Hecke test through the ordinary height projection. `HeckeDiagram.Covers` requires admissibility and realization of proper transfer, zero shifts, finite level expansions of the invariant traces and the spherical hypothesis on each Hecke stage.

The three cover assumptions use the ordinary spectral induction.

* `auxiliary` requires `R.AuxiliaryCovers` for a choice of models of the proper transfer targets throughout the diagram.
* At a quasisplit site and each $t\geq 0$, `quasi` gives `StableCover` and `ReadsRows` on every refinement above a finite set of places. For a projected representative of the extension by zero, vanishing of the stable Hecke data must imply vanishing of every regular stable orbital sum of the model.
* At any other site, `other` gives `DifferenceCover` on such a system of refinements.

These are the cover conditions with product spans after level enlargement, spectral data and transport on restricted tests described in [LevelElimination](../Ordinary/Spectral/LevelElimination.md). The proposition is conditional on them. For the full elliptic sum one also supplies `Principal`, including relevance and weight one for the self class, its matching and level properties.

## Passage to the designated component

`Covers.inputs` uses the lower kernel vanishing supplied by rank induction. For stability, take the difference of two Hecke tests with the same stable data. Apply `heckeComponent` to represent its zero extension above the prescribed places. By `ReadsRows` and `unstable_eq_rows` this representative is unstable. The stable cover and the lower kernel conditions imply that the residual vanishes there. This proves equality of the original residual values. At a nonquasisplit site `Covers.comparison` uses the difference cover to kill each slice of the difference at radius $t$. Their sum is zero.

`Covers.component` proves `AtComponent` at any nonnegative radius. The test restricts to the given component and is zero on every other component. `OnComponent` identifies the invariant value with the character sum for any estimated lift through the projection. Given any further places, take a common refinement above their union with the places required by the cover. The single projected representative there computes the invariant trace at every radius. At the specified radius the stable quotient values for **any** matching family agree with the recursive endoscopic evaluations. Their elliptically weighted sum gives the invariant value, and the corresponding sum for every fibre of every map $p$ out of $P.\Omega_i$ gives `P.traceSlice` on that fibre. The matching families exist by `Link.nonempty_matching`.

## Stabilization and specialization

The statement combines these conclusions with [HeckeConnected](HeckeConnected.md) to give `Principal.Identity` at every nonnegative radius and `Stabilizes` on the Hecke space. For each ambient parameter model it gives one choice of the invariant and stable class expansions and the stable level expansions before quantifying over the transfer map $\xi$. Thus the same expansions work for each supplied embedding, including both choices in the simple unitary comparison. `Specializes` gives the finite formula at each level and the sum on arbitrary matching tests as in [HeckeCorollary](HeckeCorollary.md).
