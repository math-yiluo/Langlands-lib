# The regular highest weight on the distinguished Harris Lie factor

## The distinguished matrix differential

Let `S` be a field over `ℂ` in the compatible coefficient tower
(`ℚ → ℝ → ℂ → S` and `K → ℂ → S`). The coefficient matrix chart
`cmHarrisCoefficientMatrixChart` identifies `S ⊗_K (K ⊗_ℚ A)` with the
product over the real places `τ` of `E` of pairs of `n × n` matrices over
`S`. For `M ∈ M_n(S)`, the supported element is the element of
`S ⊗_K (K ⊗_ℚ A)` whose chart coordinates are `(M, 0)` at
`C.distinguished` and zero elsewhere. The tangent
`cmHarrisCoefficientTangent M` is this supported element minus its image
under the base-changed involution. It is a tangent vector of the
similitude group with multiplier differential zero.

`cmHarrisMatrixDifferential D C ρ S` is the `S`-linear map
`M_n(S) → End_S(S ⊗_K W)` sending `M` to the tangent differential of the
algebraic coefficient `ρ` along `cmHarrisCoefficientTangent M`.

`cmHarrisMatrixDifferential_constantVector` states its compatibility with
scalar extension from `ℂ` to `S`: for `M ∈ M_n(ℂ)` and `v ∈ ℂ ⊗_K W`,
applying the differential over `S` to the entrywise image of `M` and to
the image `1 ⊗ v` of `v` gives the image of the differential over `ℂ`
applied to `M` and `v`. This is functoriality of the tangent differential
of `ρ` along the algebra map `ℂ → S`.

## The regularity theorem

`hasRegularHighestWeight_cmHarrisRestriction` assumes that `ρ` has regular
highest weight (`AlgebraInvolution.IsRegularHighestWeight n ρ`) and that
`σ` is a complex Lie representation of the Harris Lie algebra on
`ℂ ⊗_K W` with `IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ`.
It proves `HasRegularHighestWeight n (σ ∘ harrisDistinguishedLie
C.distinguished)`: there are a nonzero vector `w` and a strictly decreasing
integer weight `μ` such that every trace-zero strictly upper triangular
matrix `X` (entries zero on and below the diagonal) gives `σ X w = 0`, and
every trace-zero diagonal matrix `X` gives
`σ X w = (∑ₖ μₖ Xₖₖ) w`.

## Proof

The regularity hypothesis supplies a highest vector in a split chart
over a characteristic-zero field. A common extension of that field
and `ℂ` is obtained from a maximal ideal of the tensor product of the
two fields over the coefficient field. In the common field, the chart
comparison selects a matrix factor and an inner change of basis.
Positive root equations and diagonal weights in that factor pass to
the common field by functoriality of the algebraic differential.
Acting on the extended vector by the inverse change of basis transfers
the equations to the Harris factor, expressed through
`cmHarrisMatrixDifferential` over the common field. The integer weights
remain the strictly decreasing paired exponents of the given split chart.

The equations have coefficients in the complex coefficient module.
Taking a nonzero coordinate in a basis of the common field over `ℂ`
and using `cmHarrisMatrixDifferential_constantVector` descends all the
equations to a single nonzero complex vector. The first-order comparison
for the actual Harris coefficient identifies `σ` on the distinguished
factor with `cmHarrisMatrixDifferential` over `ℂ`. Expanding strictly
upper triangular and diagonal matrices in matrix units gives the two
conditions of `HasRegularHighestWeight`.

## Source and provenance

R. E. Kottwitz, *On the `λ`-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), §1, printed pp. 654–655
(the multiplier map, its kernel `G₀`, and the real points of `G₀` as a
product of unitary groups of the given signatures over the real places),
and printed p. 658 (concentration of the cohomology in the middle degree
for a regular coefficient, by Vogan–Zuckerman). Registered
`kottwitz-1992-lambda-adic-simple-shimura`, SHA256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.

The source supplies the setting: the real similitude group, its unitary
factors, and a regular algebraic coefficient. The matrix differential on
the distinguished factor and the transport of the highest weight to it are
derived in this module. The field extension, the inner change of basis in
the matrix chart, and the coordinate descent show that the regularity of
the algebraic coefficient gives regularity of its restriction to the
trace-zero Lie algebra of the distinguished factor.
