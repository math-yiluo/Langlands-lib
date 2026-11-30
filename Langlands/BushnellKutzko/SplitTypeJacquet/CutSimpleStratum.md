# Uniformizer contractions for a simple stratum

Module `Langlands.BushnellKutzko.SplitTypeJacquet.CutSimpleStratum`. Notation as in
`CutIdempotent` and `SupportFact`: `𝓛` is a chain over `𝒪[F]` normalized by `Eˣ`, with order
`𝔄`, `a` is cuspidal layer data on its relative chain, `ε = cutF j` is the projection onto the
layers before the cut `j`, and `ζ_E = zetaE j` is the automorphism `ϖ_E ε + (1 - ε)`.

- `isTypeContraction_zetaE`: let `[𝔄, s, 0, β]` be a simple stratum with a choice of defining
  sequence, and suppose that `β` is the image of an element of `E` and that `Eˣ` normalizes
  the chain of `𝔄`. Then for every `j`,
  `IsTypeContraction J (upperGroup ε) (leviGroup ε) (lowerGroup ε) ζ_E` holds for
  `J = J(β, 𝔄)` (`simpleJ`).
- `exists_zetaF_factorization`: let `β ∈ E` and let `ϖ_F` be a uniformizer of `F`. The
  automorphism `ϖ_F ε + (1 - ε)` (`contraction` of the scalar unit `ϖ_F`) equals
  `u ζ_E^k` for a natural number `k` and an element `u` of
  `relativeUnitFiltration 𝓛 β 0`, the units of `𝔄` commuting with `β`, and `u` commutes
  with `ζ_E`. This statement needs no stratum.

Proof of `isTypeContraction_zetaE`. Let `𝔍 = 𝔍(β, 𝔄)`. The theorems
`simpleStratumLatticeProperties` and `simpleStratumGroupProperties` of the Library give that
`𝔍` is a subring of `𝔄` containing the centralizer order `𝔅 = 𝔄 ∩ End_{F[β]}(V)`, that
`J = U(𝔄) ∩ 𝔍`, and that `𝔍` is stable under conjugation by the elements of the centralizer of
`β` that normalize the chain. The projection `ε` is `E`-linear and lies in `𝔄`
(`cutF_mem_order`), so `ε ∈ 𝔅 ⊆ 𝔍`. The scalar `c = ϖ_E` lies in `𝔅`, commutes with `β` and
normalizes the chain, so `c ∈ 𝔍` and conjugation by `c` and by `c⁻¹` preserves `𝔍`. The
off-diagonal corners of `𝔄` with respect to `ε` lie in its radical (`cutF_offDiagonal`).
These are the hypotheses of `isTypeContraction_cutUnit` of the module `CutContraction`, with
the subring `R = 𝔍`.

Proof of `exists_zetaF_factorization`. The map `u ↦ u ε + (1 - ε)` is a group homomorphism
from `Eˣ` to the automorphisms of `V`, and sends units of the integers of `E` into
`relativeUnitFiltration 𝓛 β 0`. In `E` write `ϖ_F = u ϖ_E^k` with `u` an integral unit and
`k` an integer (`subfieldUnit_factorization`). Multiplication by `ϖ_F` and by `ϖ_E` shift
the chain by positive amounts (`fieldShift_baseUniformizer`, `fieldShift_uniformizer_pos`),
and the shift of `ϖ_F` is `k` times that of `ϖ_E`, so `k ≥ 0`. Applying the homomorphism
gives the factorization, and the two factors commute because `Eˣ` is commutative.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993). The ring `𝔍(β)` and its ideals are (3.1.10)(iv), printed pp. 93–94 (PDF pp. 105–106);
its invariance under conjugation by `𝔎(𝔅_β)` is (3.1.11), printed p. 94 (PDF p. 106); the
decomposition `𝔍(β) = 𝔅_β + 𝔍^{[(r+1)/2]}(β)` is used in the proof of (3.1.13) on the same
page; `J(β, 𝔄) = 𝔍(β, 𝔄) ∩ U(𝔄)` is (3.1.14), printed p. 95 (PDF p. 107). That a prime
element of `E` shifts a chain normalized by `Eˣ` by a positive integer `e'`, with
`e' = e(𝔄|𝔬_F)/e(E|F)`, is (1.2.1) and (1.2.4), printed pp. 24–25 (PDF pp. 36–37). The
element `ζ_E` is the element `ζ` with blocks `ϖ_E` and `1` of the proof of (8.3.9), printed
p. 294 (PDF p. 306), and the Iwahori decomposition of `ζ J'' ζ⁻¹` is used in the proof of
(8.3.10) on the same page, for the group `J'' = H¹(β, 𝔄')(J(β, 𝔄') ∩ P')` and a chain of
relative period two. Here the group is `J(β, 𝔄)` itself and the cut is taken at any `j` in
the given chain. The book has no counterpart of `exists_zetaF_factorization`: it is used in
the Library to pass from powers of `ζ_E` to powers of the contraction by a uniformizer of
`F`, for which the module `PositiveDepthNonmaximalTypeJacquetReduction` proves the
contraction properties. Both proofs are internal to the Library.
