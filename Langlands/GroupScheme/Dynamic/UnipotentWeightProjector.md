# Weight blocks of points of a dynamic unipotent subgroup

For a cocharacter `ψ : 𝔾_m → GL_n` over a ring `R`, the weight projector
`GeneralLinear.weightProjector ψ a` is the matrix of `T^a`-coefficients of
`ψ(T)` (`GeneralLinearCocharacterWeights`). This module proves that a point `x`
of the dynamic unipotent subgroup `U(ψ)` is the identity on each weight block:
`E_a · x · E_a = E_a` for every weight `a`. This is the matrix form of the
standard fact that `U(ψ)` acts trivially on the graded pieces of the weight
filtration `V_{≥ a}` of `ψ` (Conrad–Gabber–Prasad, *Pseudo-reductive groups*,
2nd ed., §2.1, for the dynamic description of `U(ψ)`).

## Declarations

In `Langlands.GroupScheme.GeneralLinear`:

- `weightProjector_innerIso`: conjugating `ψ` by the inner automorphism of a
  base point `g ∈ GL_n(R)` conjugates every weight projector: `E_a(gψg⁻¹) = g E_a(ψ) g⁻¹`.
- `weightProjector_diagonalCocharacter`: for the diagonal cocharacter with
  exponents `e : n → ℤ`, `E_a` is the diagonal indicator matrix of `{i | e i = a}`.
- `diagonal_indicator_mul_mul_of_blockUnipotent`: a matrix `Y` with
  `Y i j = δ_{ij}` whenever `e i ≤ e j` satisfies `D_a Y D_a = D_a` for the
  diagonal indicator `D_a` of `{i | e i = a}`.
- `affinePointsEquiv_apply_of_mem_blockUnipotent`: a point of the block
  unipotent subgroup functor `blockUnipotent n R e` has coefficient matrix equal
  to the identity on all entries `(i, j)` with `e i ≤ e j`.
- `exists_weightProjector_eq_conj_diagonal` (over a field `K`): there are
  `g ∈ GL_n(K)` and `e : n → ℤ` with `E_a(ψ) = g⁻¹ D_a g` for all `a`, and such
  that for every `K`-algebra `A` and `x ∈ U(ψ)(A)` the conjugate `g x g⁻¹` is
  the identity on the entries `(i, j)` with `e i ≤ e j`.
- `weightProjector_mul_mul_weightProjector_of_mem_unipotent` (over a field
  `K`, points over any `K`-algebra `A`): `E_a · x · E_a = E_a` for
  `x ∈ U(ψ)(A)`, the projectors read in `A`.

In `Langlands.GroupScheme.MatrixRepresentation`:

- `weightProjector_mul_affineMatrix_mul_of_mem_unipotent`: for a matrix
  representation `ρ` of `G`, a cocharacter `ν` of `G` and `x ∈ U(ν)(A)`,
  `E_a(ρ ∘ ν) · ρ(x) · E_a(ρ ∘ ν) = E_a(ρ ∘ ν)`.

## Proof

Over a field, `ψ` is conjugate by a base point `g` to a diagonal cocharacter
(`exists_matrix_innerIso_comp_eq_diagonalCocharacter`). Conjugation transports
weight projectors (`weightProjector_innerIso`, from the naturality of the weight
matrix under the inner automorphism) and unipotent subgroups
(`Dynamic.mem_unipotent_conj`), and the unipotent subgroup of a diagonal
cocharacter is the block unipotent subgroup (`unipotent_diagonalCocharacter`).
For the diagonal case the identity `D_a Y D_a = D_a` is an entrywise
computation: the entries `(i, j)` with `e i = e j = a` of `Y` are those of the
identity matrix. Conjugating back gives the claim for `ψ`. For a representation
`ρ`, the point `ρ(x)` lies in `U(ρ ∘ ν)` (`Dynamic.unipotent_le_comap`), and the
general-linear case applies.
