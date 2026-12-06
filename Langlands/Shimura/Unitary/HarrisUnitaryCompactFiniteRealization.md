# Compact-finite vectors in a Harris quotient constituent

The Harris matrix group is defined for all `n : ℕ`. For `n ≥ 1` its distinguished factor is `U(n−1,1)` with `K₁ = U(n−1) × U(1)`. It is noncompact for `n ≥ 2`. The other factors are `U(n)`, and all factors are trivial for `n = 0`.

For a Hilbert representation `σ` of the Harris matrix group and a square-integrable quotient realization `L`, `HarrisUnitaryCompactFiniteRealization L σ` records an isometric group intertwiner, a smooth quotient constituent with Hilbert space equal to its range, and a linear equivalence from the constituent's smooth compact-finite space to `harrisUnitaryFinite σ`. The equivalence is compatible with the smooth embedding into `L`.

`exists_harrisUnitaryCompactFiniteRealization` constructs this data for `1 < n` when the subgroup defining the left quotient is discrete and the quotient is compact. It assumes that `σ` is continuous, unitary and topologically irreducible and that a nonzero bounded intertwiner into `L` is given.

## Proof

For the given intertwiner `T`, unitarity implies that `T* T` commutes with the source action. The unitary commutant theorem `exists_eq_scalar_of_unitary_commute` makes `T* T` scalar. Its norm is `‖T‖²`, which gives `‖T v‖ = ‖T‖ ‖v‖`. Dividing by `‖T‖` gives the isometric intertwiner.

The range is closed by completeness and is invariant by equivariance. Pullback along the isometry transfers topological irreducibility to the range. `harrisUnitaryHarishChandra` then gives an irreducible admissible smooth compact-finite constituent. The proof uses `harrisUnitaryConstituentDense` to show that its inverse image along the isometry is dense in the source Hilbert space.

`compactHilbertAdmissibility` identifies the inverse image with all the vectors finite under the compact stabilizer. `harrisUnitaryCompactComparison` identifies the compact stabilizer with the block subgroup by the identity on the underlying group elements. They therefore give the same orbit span for any source vector. Restricting the inverse of the isometry to the smooth constituent gives the asserted linear equivalence.
