# Purity of the Harris CM level cohomology

`cmHarrisLambdaLevelFrobeniusPurity` proves
`CMHarrisLambdaLevelFrobeniusPurityStatement`. It uses
`cmHarrisCoefficientPointwisePurity`,
`cmHarrisCoefficientLambdaReduction` and `cmHarrisLevelFrobeniusSpecialization`
to relate the level cohomology to the closed fibre. The scalar action of weight `w`
gives weight `i + w` on cohomology in degree `i`.

The proof uses `exists_cmHarrisCoefficientModel` to obtain a finite set of
exceptional rational places and takes their residue characteristics as the
exceptional primes. At each remaining prime `p₀`, the choice of `θ` selects a
place `v` above `p₀` and the model has a smooth proper closed fibre. For a
coefficient prime `ℓ ≠ p₀`, the projection to `λ` gives a lisse reduction
system over `𝒪_λ` of pointwise weight `w` on that closed fibre.

Starting with an eigenvalue on the level cohomology, Frobenius specialization
gives an eigenvalue on the geometric special-fibre cohomology read through
`K_λ`. The coefficient comparison identifies it with an eigenvalue for the
lisse `𝒪_λ`-system after extension to `K_λ` and then to `ℂ` along `ι`. The
proof applies `smoothProperLisseSystemPurity` with the first power of Frobenius, using
the projection identities of `placeGeometricSpecialFrobenius`. Finally,
`placeResidueField_card` identifies the cardinality in the Weil number
condition with the absolute norm of `v`.

The special-fibre derived categories are chosen by lifting homs in the
derived categories with small homs. The same choices occur in the two
eigenvalue comparisons and in the application of smooth proper purity.

Kottwitz describes the weight calculation using a smooth projective
reduction and pointwise purity in §5, printed p. 661. The cohomological
weight shift is the proper case of Deligne's Corollary 3.3.6, printed p. 206.

- R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. **108** (1992). Source
  `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
- P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980).
  Source `deligne-1980-weil-ii`, SHA-256
  `99d3c62a83fd9fb41af17d165e4a63d7120a7edf3c5c4a409fa50f2e64b1cd20`.
