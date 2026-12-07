# Independence of the archimedean compact picture from the parameter

## Statement

`compactPictureParameterIndependenceFor` proves
`CompactPictureParameterIndependenceFor F` for every `RCLike` field `F`.
`compactPictureParameterIndependence` proves
`CompactPictureParameterIndependence`, the conjunction over `ℝ` and `ℂ`. Both
statements are defined in
`Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionInputs`.
The statement says: for every block shape `B`, every family of blocks `π` and
all `s, t ∈ ℂ^m`, the compact restrictions of the `K`-finite functions of
`I(π, s)` and of `I(π, t)` form the same space of functions on `K × M`, that
is, the ranges of `compactRestriction (s := s)` and
`compactRestriction (s := t)` are equal.

This is the identification of the compact pictures of `I(π, s)` for all `s` by
flat sections: multiplying a function of `I(π, s)` by a weight
`g ↦ ∏_i Λ_i(g)^{t_i - s_i}` with `Λ_i(m u k) = |det m_i|_F` changes its
inducing exponent from `s` to `t` and does not change its restriction to `K`
(C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
ÉNS 22 (1989), §I.1; J. Arthur, *Intertwining operators and residues I*,
J. Funct. Anal. 84 (1989), §1, for the parameter-independent compact model).

## Proof

The Library module
`Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights`
constructs this multiplication as the linear map
`changeExponents B π s t : inducedKFinite π s →ₗ[ℂ] inducedKFinite π t`, and
`compactRestriction_changeExponents` states that it keeps the compact
restriction fixed. Hence every compact restriction of a function of `I(π, s)`
is the compact restriction of a function of `I(π, t)`, so the range at `s` lies
in the range at `t`. Exchanging `s` and `t` gives the reverse inclusion, and
`le_antisymm` gives equality. The conjunction over `ℝ` and `ℂ` is the pair of
the two instances.
