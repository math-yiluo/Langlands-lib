# Poisson summation for the division-algebra theta kernel

Let `F` be a number field and `A` a finite-dimensional `F`-algebra.
Write `G` for the unit group scheme of `A` in the basis `Module.finBasis F A`,
`B = 𝔸_F ⊗_F A` for the adelic algebra and `G(F)`, `G(𝔸_F)` for the rational
and adelic group points. The results below that involve the Gram matrix `C`
or the twist `T` assume in addition that `A` is nontrivial, that every
nonzero element of `A` is a unit (the hypothesis `hdiv`) and that `A` is
central simple over `F`.

## The kernel and its majorant

For a test `Φ : B → ℂ` and `x, y ∈ G(𝔸_F)`,

* `divisionTheta F A Φ x y = Σ_(γ ∈ G(F)) Φ(x⁻¹ γ y)`, an unconditional sum
  (`tsum`, with value `0` when the family is not summable), and
* `divisionThetaNorm F A Φ x y = Σ_(γ ∈ G(F)) ‖Φ(x⁻¹ γ y)‖` in `[0, ∞]`.

Here `x⁻¹ γ y` is the product in `G(𝔸_F)`, `γ` is embedded by the principal
map, and the product is read in `B` through `adelicUnitEquiv`.
`enorm_divisionTheta_le` bounds the norm of the first by the second.

`rationalUnitEquiv` identifies `G(F)` with the units of `A`, using the affine
point equivalence of the unit scheme at the coefficient ring `F` followed by
`F ⊗_F A ≅ A`. `adelicUnitEquiv_rational` proves that the principal adelic
point of `γ` is `1 ⊗ γ` in `B`. The proof uses naturality of the affine point
equivalence along `F → 𝔸_F` and checks the resulting identity on pure tensors.

`rowTest F A Φ` is `Φ` composed with the inverse of the row coordinates
`rowCoordinates F A : B ≃ 𝔸_F^(1×d)` in the scalar extension of
`Module.finBasis F A`, where `d = dim_F A`. `rowTest_zero` gives its value at
the zero row. When `rowTest F A Φ` is continuous, `continuous_unitTest` shows
that `g ↦ Φ(g)` is continuous on `G(𝔸_F)`. Then
`stronglyMeasurable_divisionTheta` and `measurable_divisionThetaNorm` show that
both sums are measurable in `(x, y)` for the Borel σ-algebra of the
second-countable group `G(𝔸_F)` and its product σ-algebra.

## Reduction to the row theta series

Write `C` for the reduced-trace Gram matrix `adelicTraceGram F A hdiv` and
`T(x, y)` for `adelicTwist F A hdiv x y`. The latter is the matrix acting on
coordinate rows by `z ↦ x⁻¹ z y`.

Under `hdiv` the units of `A` are exactly the nonzero elements. Their
coordinate rows are therefore exactly the nonzero rows of `F^(1×d)`. The
coordinate row of `1 ⊗ γ` is the image of the rational row of `γ`.
`row_adelicTwist` then gives `Φ(x⁻¹ γ y) = rowTest Φ(ξ_γ T(x, y))` for the
rational row `ξ_γ` of `γ`. Reindexing the sum along this bijection onto the
nonzero rational rows proves

* `divisionTheta_eq_thetaSum`: `divisionTheta F A Φ x y = thetaSum F d (rowTest F A Φ) (T(x, y))`,
* `divisionThetaNorm_eq_thetaNorm`: the same identity for `divisionThetaNorm`
  and `thetaNorm`.

## Test properties

For a Schwartz–Bruhat test `Φ` (`IsSchwartzBruhat F A Φ`), `rowTest_properties`
gives continuity and row domination of `rowTest F A Φ`. `rowTest_fourier`
reads the reduced-trace transform `fourier F A Φ` in row coordinates as the
row transform for the standard character evaluated at `z C`. This rests on
`fourier_eq_row`. `rowTest_fourier_properties` proves continuity and row
domination of the transformed row test. It applies `fourierTransform_properties`
with `isStandardStandardCharacter`, and stability of row domination under right
multiplication by `C`.

## Poisson summation

`divisionTheta_poisson` proves that for a Schwartz–Bruhat test `Φ` and
`x, y ∈ G(𝔸_F)`,

`divisionTheta Φ x y + Φ(0) = |det T(x, y)|⁻¹ (divisionTheta (fourier Φ) y x + (fourier Φ)(0))`.

The proof starts from row Poisson summation `thetaSum_poisson` for
`rowTest F A Φ` at `T(x, y)`, which brings in the inverse transpose
`T(x, y)⁻ᵀ`. On the transformed side, `rowTest_fourier` writes the swapped
kernel as `thetaSum` of the row transform at `T(y, x) C`. The adjoint identity
`adelicTwist_swap` gives `T(y, x) C = C T(x, y)⁻ᵀ`. Because `C` is a rational
matrix, `thetaSum_rational_mul` removes the left factor. The zero terms are
`Φ(0)` and `(fourier Φ)(0)`, by `rowTest_zero` and `rowTest_fourier` at the
zero row.

## Instance path

The module locally removes the instance
`Module.FaithfullyFlat.instOfNontrivialOfFree`. Under `Nontrivial A` that
instance gives a second proof of `Module.Free F A`, and hence a second
elaboration of `FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`. The
two elaborations are definitionally equal, but the group scheme is
reducible, so unifying them unfolds its construction. The removal keeps
the instance path of the definitions this module uses. It does not
affect importing modules.

## Sources

The nonzero lattice and the separate zero term are the division-algebra case
of A. Weil, *Basic Number Theory*, 2nd ed. (1973), Chapter XI §2,
Proposition 2 and its proof, printed pp. 203–206 (PDF pp. 220–223)
(`weil-1973-basic-number-theory`, SHA-256
`32fff78f8ccc5d6378907941e26746c34e20fc3adf5096508844cfe8a301e33b`). The
two-sided translation of the summation variable follows R. Godement and
H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
260 (1972), §13, after equation (13.4), printed p. 177 (PDF p. 187)
(`godement-jacquet-1972-zeta-simple-algebras`, SHA-256
`86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568`).
