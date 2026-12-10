# The character of `ξK` is the restriction of the holomorphic model

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignUnitary` proves
`trace_eq_modelHom_unitary σ hσ κ ξK ξ hirr hhw hdiff γ`: let `σ(X) = J X* J`,
`J = signatureMatrix (m + 1) p`, let `(ξK, ξ)` be a finite-dimensional representation of
`U(p, q) = σ.unitary` whose differential `ξ` (`IsUnitaryDifferential σ ξK ξ`) is irreducible of
highest weight `κ`. Then for every `γ ∈ U(p, q)`,

`tr ξK(γ) = tr M(γ)`,

where `M = modelHom κ` is the holomorphic model of `GL_{m+1}(ℂ)` of highest weight `κ` (module
`SignModel`).

## Proof

`κ` is decreasing (`antitone_of_isHarrisUnitaryHighestWeight`, module `SignDominance`), so
`modelLie κ` is irreducible of highest weight `κ` (`modelLie_irreducible_highestWeight`). Two
irreducible representations of `HarrisUnitaryLieAlgebra (m + 1) Unit` with the same highest weight are
isomorphic (`exists_equiv_of_harrisUnitaryHighestWeight`,
`Langlands.Shimura.Unitary.HarrisUnitaryHighestWeightEquivalence`); let `e : W ≃ ℂ^d` be such an
isomorphism from `ξ` to `modelLie κ`. The involution is the signature involution
(`eq_productUnitaryInvolution`, module `CentralizerMass`), whose unitary group has the exponential
Lie algebra `unitaryLie` (`isExpLieAlgebra_unitaryLie`). Along `t ↦ exp(tX)` in `U(p, q)` the
derivatives of `ξK` are given by `ξ` (hypothesis `hdiff` with `isUnitaryTangent_expG`), and those of
`M` by `modelLie κ` (`hasDerivAt_modelHom`). Since `U(p, q)` is connected
(`mem_connectedComponentOfOne_unitary`), `intertwines_of_isExpLieAlgebra` (module `SignGroup`)
gives `e ∘ ξK(γ) = M(γ) ∘ e`, and the traces agree by `LinearMap.trace_conj'`.

## Sources

This is the step "Its restriction to `U` is `ξK`, because `U(p, q)` is connected and both have
differential `ξ`" of the item *(0)* of the derivation in the Markdown page of
`UnitaryEulerPoincareAssociationStatement`.
