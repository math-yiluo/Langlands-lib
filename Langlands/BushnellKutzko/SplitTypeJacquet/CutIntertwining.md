# Intertwining the layer inflation at the split-type cut

Module `Langlands.BushnellKutzko.SplitTypeJacquet.CutIntertwining`. Notation as in
`CutIdempotent` and `SupportFact`: `𝓛` is a chain over `𝒪[F]` normalized by `Eˣ`, `a` is
cuspidal layer data on its relative chain, `ε = cutF j`, and `ζ_E = zetaE j`.

- `intertwines_inflation_iff`: let `J` contain `U(𝔅)` and let `ξ` be a representation of `J`
  whose restriction to `U(𝔅)`, along `relativeUnitFiltrationEquiv`, is equivalent to
  `a.inflation`. An `E`-linear automorphism `x` intertwines `a.inflation` with itself if and
  only if its restriction of scalars intertwines `ξ|_{U(𝔅)}` with itself.
- `zetaRelative j` is the `E`-linear automorphism `ϖ_E ε_E + (1 - ε_E)`, with `ε_E = cutE j`.
  `relativeEndUnits_zetaRelative`: its restriction of scalars is `zetaE j`.
- `layerReduction_zetaRelative`: if `x` and `ζ x ζ⁻¹`, for `ζ = zetaRelative j`, both lie in
  the unit group of the relative order, they have the same `layerReduction`. The diagonal
  corners of `ζ x ζ⁻¹` and `x` with respect to `ε_E` agree, because `ζ` acts on each summand
  by a scalar of `E`. The difference is a sum of two off-diagonal corners of an element of
  the order, which lie in the radical by `cutF_offDiagonal`, so it acts by zero on every
  layer.
- `intertwines_inflation_zetaRelative`: if the tensor space of the layer factors is
  nontrivial, the identity is a nonzero intertwiner of `a.inflation` at `zetaRelative j`.
- `intertwines_cut_and_support`: let `j < e` and suppose the factor classes of the layers
  before `j` differ from those of the layers from `j` on. Let `J ≤ U(𝔄)` contain the image
  of `U(𝔅)`, let `IsTypeContraction J (upperGroup ε) (leviGroup ε) (lowerGroup ε) ζ_E` hold,
  and let `ρ` be a representation of `J` with
  `representationSelfIntertwining ρ = J · I · J`, where `I` is the image of the
  self-intertwining set of `a.inflation`. Then `ζ_E` intertwines `ρ`, and every
  `y ∈ upperGroup ε` that intertwines `ρ` with `ζ_E y ζ_E⁻¹ ∈ J` lies in `J`. The first part
  is `intertwines_inflation_zetaRelative`; the second is `mem_of_mem_selfIntertwining`, with
  the Iwahori factorization supplied by the contraction hypothesis.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993). The hypothesis on `representationSelfIntertwining ρ` is the conclusion of (5.3.2)(i),
`I_G(κ ⊗ ξ) = J I_{Bˣ}(ξ | U(𝔅)) J`, printed p. 176 (PDF p. 188). The element `ζ_E` is the
element `ζ` with blocks `ϖ_E` and `1` in the proof of (8.3.9), printed p. 294 (PDF p. 306),
where it is said to intertwine the type; the support statement is the corresponding step of
the proof of (8.3.10), printed pp. 294–295 (PDF pp. 306–307). The book works with a chain of
relative period two obtained after grouping equal factors; here the cut is taken in the
given chain and the layer computation is internal to the Library. The intertwining identity
uses the convention of `intertwiningSpace` of the Library.
