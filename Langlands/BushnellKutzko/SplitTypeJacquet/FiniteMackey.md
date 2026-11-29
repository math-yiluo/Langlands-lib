# Harish–Chandra intertwining for separated cuspidal factors

Module `Langlands.BushnellKutzko.SplitTypeJacquet.FiniteMackey`. Finite-group input for the
Jacquet nonvanishing of split types.

## Coarse blocks and lower corners

For a block shape `B` of `n` and a cut `j`, `InFirst B j a` says that the coordinate `a` lies
in one of the first `j` blocks, and `coarseBlock B j` is the two-valued block function (`0` on
the first `j` blocks, `1` on the others). `blockTriangular_of_mem_parabolic`: elements of the
standard block parabolic `B.parabolic k` are block upper triangular for `coarseBlock B j`;
`blockTriangular_permutation`: so is the permutation matrix of a permutation preserving the
first `j` blocks.

`Corner B j k` is the space of matrices with rows outside and columns inside the first `j`
blocks; `cornerMatrix` places such a matrix in `Matrix (Fin n) (Fin n) k`, and corners multiply
to zero (`cornerMatrix_mul`). `lowerUnip X = 1 + cornerMatrix X` is invertible with inverse
`lowerUnip (-X)`, and `lowerUnip (X + Y) = lowerUnip X * lowerUnip Y`.
`eq_zero_of_blockTriangular_lowerUnip`: a lower corner unipotent that is coarse upper triangular
is the identity.

## Finite intertwining bound

For a finite field `k` and a Harish–Chandra datum `E` (a block shape with an irreducible
cuspidal class in each block), `parabolicRep E` is the Levi tensor `E.leviRep` inflated to the
standard parabolic `P`.

Suppose no block among the first `j` carries the label of a block after them.
`blockTriangular_inv_of_intertwines` takes an element `x ∈ GL_n(k)` and a nonzero linear map
`T : E.leviRep → E.leviRep` with `T ∘ λ(q) = λ(x q x⁻¹) ∘ T` for every `q ∈ P` with
`x q x⁻¹ ∈ P`. It proves that the matrix of `x⁻¹` is block upper triangular for
`coarseBlock E.shape j`.

Write `x⁻¹ = p₁ w' p₂` with `w'` the inverse permutation matrix of the minimal
representative `w` of `P x⁻¹ P` (`parabolicDoubleCoset_bijective`). The map
`T' = λ(p₂) ∘ T ∘ λ(p₁)` is a nonzero Mackey intertwiner at `w'`, so the
Harish–Chandra Mackey term at `w` is nonzero. By `conjugatesLevi_of_mackeyTerm_ne_zero` and
`harishChandraMackeyTerm_eq_ite`, `w` matches the blocks and their labels. The separation
hypothesis forces it to preserve the first `j` blocks. The matrices of `p₁`, `w'` and `p₂`
are each block upper triangular for the cut, hence so is their product.

`mackey_lowerCorner_eq_zero` applies this bound to `x = lowerUnip X`. With the same
label hypothesis and `X ≠ 0`, every linear map satisfying the displayed intertwining
condition is zero. A nonzero map would make `lowerUnip (-X)` block upper triangular
for the cut, forcing `X = 0` by the lower-corner calculation.

The bound gives the finite part of the intertwining restriction used in the proof
of Bushnell and Kutzko (1993), (8.3.10), printed pp. 294–295 (PDF pp. 306–307).

## Retractions

`exists_equivariant_leftInverse` (Maschke averaging): an injective equivariant linear map
between complex representations of a finite group has an equivariant linear left inverse,
namely the average `|H|⁻¹ ∑ σ(h⁻¹) ∘ φ ∘ τ(h)` of any linear left inverse `φ`.

`retraction_lowerUnip_eq_zero`: let `τ` be a representation of `GL_n(k)`, `f` a
`P`-equivariant map from `λ` into `τ` and `ψ` a `P`-equivariant map back. Under the same label
hypothesis, `ψ ∘ τ(lowerUnip Y) ∘ f = 0` for every nonzero corner `Y`; the composite satisfies
the twisted equivariance of `mackey_lowerCorner_eq_zero`.
