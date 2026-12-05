# Existence of principal-series parameters for spherical chart representations

`Langlands.Shimura.KottwitzUnramified.sphericalParameterExistence` proves
`SphericalParameterExistenceStatement σ n`. Under its hypotheses, an admissible smooth
representation `π` with `c.IsSphericalIrreducible Ω π` admits an unramified character
`ξ : c.torus →* Ωˣ` for which `Ω ⊗_L π` is a subquotient of the unnormalized principal
series `c.principalSeries ξ`. [Statement](KottwitzSphericalParameterStatement.md)

The proof applies `sphericalParameterExistence_of` to `chartLevelCompactOpen` and
`sphericalHeckeCharacterRealization`. Compact openness lets the reduction use admissibility
and average over `c.level`. The finite-dimensional space of level-fixed vectors of
`Ω ⊗_L π` has a nonzero common eigenvector for the commutative Hecke algebra. The realization
theorem extends its eigencharacter across the Satake map and constructs a nonzero level-fixed
vector in an unramified principal series with that same eigencharacter. The Hecke action
determines the averages of translates in both representations. Matching these averages
gives an equivariant surjection from the span of the principal-series vector's translates
onto `Ω ⊗_L π`. [Reduction](KottwitzSphericalParameterReduction.md),
[compact openness](KottwitzChartLevelCompactOpenProof.md),
[character realization](KottwitzSatakeCharacterProof.md)

The Satake and subquotient steps follow the mathematical route of Cartier,
*Representations of p-adic groups: a survey*, in *Automorphic Forms, Representations
and L-Functions*, Part 1 (1979), §4.2–4.4, printed pp. 147–152.
