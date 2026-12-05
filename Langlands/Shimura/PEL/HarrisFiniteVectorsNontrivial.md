# Nonzero `K_∞`-finite vectors

Module `Langlands.Shimura.PEL.HarrisFiniteVectorsNontrivial`.

Notation as in `Langlands.Shimura.PEL.HarrisArchimedeanCentralizerCompact`: `G = G(ℝ)` for
`D.rationalInvolution`, `K_∞ = D.archimedeanCentralizer C`, and `normOne σ` the slice
`|ν| = 1`. A `P : RealRepresentation D C` is a Hilbert realization of `G` (module
`Langlands.Shimura.PEL.HarrisKottwitzRealTests`) with its subrepresentation
`P.finitePart` of `K_∞`-finite vectors.

## Contents

* `mem_archimedeanCentralizer_of_mem_center`: the centre of `G` lies in `K_∞` (a centralizer).
* `normalized_mem_archimedeanCentralizer`: for `g ∈ K_∞`, the element `normalized σ g` of the
  slice, which is `g` divided by the central scalar `scalarPoint σ (scale σ g)`, lies in
  `K_∞`.
* `RealRepresentation.nontrivial_finitePart`: if `P` is unitary on `|ν| = 1`
  (`P.IsUnitaryOnNormOne`) and has a central character `χ`
  (`HasCentralCharacter σ P.linearAction χ`), then `P.finitePart.toSubmodule` is
  nontrivial.

## Proof of `nontrivial_finitePart`

The group `K₁ = K_∞ ∩ normOne σ` is compact
(`isCompact_archimedeanCentralizer_inf_normOne`) and acts unitarily and strongly
continuously on the nonzero Hilbert space of `P`. The Library's
`CompactUnitary.exists_finiteDimensional_invariant` (module
`Langlands.Representation.Unitary.CompactGroupFiniteType`) gives a nonzero
finite-dimensional `K₁`-invariant subspace `V`. Every `g ∈ K_∞` is
`g = z · normalized σ g` with `z` central and `normalized σ g ∈ K₁`, and `z` acts by the
scalar `χ(z)`, so `V` is `K_∞`-invariant. A nonzero vector of `V` is therefore
`K_∞`-finite (`FiniteVectors.isFiniteVector_of_mem`).
