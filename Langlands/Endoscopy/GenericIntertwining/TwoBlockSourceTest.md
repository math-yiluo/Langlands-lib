# The source Jacquet family on a box section

Notation: `B₀ = Shahidi.twoBlocks (m+1) (n+1)`, `π = twoBlockFactors π₀ π₁` with central
characters `ω₀`, `ω₁`, `μ` an additive Haar measure on `F`, and `ℓ₀`, `ℓ₁` functionals on
`π₀`, `π₁`. The Jacquet family `Ω` of the `BlockModels` source induction is a multiple `κ` of
the Levi source functional built from Shahidi's Jacquet integrals, by
`source_eq_mul_leviSourceFunctional` (module `TwoBlockWhittakerComparison`). This module
determines `κ` by evaluating both sides on one test section.

## Results

- `offDiagonal_mem_iff_reverseCoordinates`: an element of the domain of the Jacquet cell of
  `B₀` has all off-diagonal entries in a set `S ∋ 0` exactly when all entries of its
  rectangular coordinates `reverseCoordinates` (module `TwoBlockCellGeometry`) lie in `S`.
- `twoBlocks_reverse_radicalEntryDimension`: the radical of the reversed shape `(n+1, m+1)`
  has `(n+1)(m+1)` coordinates.
- `rectangularMeasure_box`: the rectangular measure built from `μ` gives the box of
  `(n+1) × (m+1)` matrices with all entries in `S` the mass `μ(S)^((n+1)(m+1))`.
- `source_coefficient_test`: assume the Shahidi Jacquet functional `J (s 0 - s 1)` is given on
  cell sections by the Jacquet integral of `ℓ₀ ⊗ ℓ₁` for `rectangularMeasure μ (n+1) (m+1)`.
  Let `Ω` be a Jacquet family for a functional `ω` of the block tensor product, with the
  measure `μ`. If `Ω_s(source f) = κ · leviSourceFunctional J s f` for all `f`, then for every
  vector `v` of the tensor product `π₀ ⊗ π₁`,

  `κ · (ℓ₀ ⊗ ℓ₁)(v) = ω₀(-1)^(n+1) · ω(e⁻¹ v)`,

  where `e` is the Library's `balancedShahidiSourceTensorEquiv` at `s 0 - s 1`.

## Proof of `source_coefficient_test`

Let `S` be the set of integers on which `ψ` is trivial. It is compact and open, contains `0`
and has positive finite measure. Let `Ψ` be the indicator of the box of matrices with
entries in `S`. The Library's `twoBlockCellSection` gives a section `g₀` of Shahidi's source
induction at `s 0 - s 1` whose restriction to the open cell is `Ψ(X) e⁻¹(v)` at the cell point
of `X`. Let `f` be the vector of the induced model with `balancedSourceChart f = g₀`.

- Value of `Ω`: by `inducedEval_long_inv_mul` (module `TwoBlockCellGeometry`), the value of `f`
  at `long⁻¹ n` is `ω₀(-1)^(n+1)` times its value at `w_(m,n) n`. For `n` in the cell this is the
  value of `g₀` at the cell point of the rectangular coordinates of `n`.
  `JacquetFamily.eval_test_offDiagonal` (module `TwoBlockCellMass`) then gives
  `Ω_s(source f) = μ(S)^((n+1)(m+1)) · ω₀(-1)^(n+1) · ω(e⁻¹ v)`.
- Value of the Levi source functional: it is the Jacquet integral of `g₀`. Its integrand is
  `(ℓ₀ ⊗ ℓ₁)(v)` on the box and `0` off it, so its value is
  `μ(S)^((n+1)(m+1)) · (ℓ₀ ⊗ ℓ₁)(v)` by `rectangularMeasure_box`.

Comparing the two values and dividing by `μ(S)^((n+1)(m+1)) ≠ 0` gives the identity.
