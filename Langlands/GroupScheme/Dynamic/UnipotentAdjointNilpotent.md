# Unipotent adjoint action of dynamic unipotent points

This module proves that, over a field `k`, the adjoint action on the Lie algebra of a
rational point of a dynamic unipotent subgroup, and in particular of a rational point of
the root subgroup of a nonzero character of a split torus, is unipotent: `Ad(g) - 1` is
nilpotent. Mathematically this is the familiar fact that unipotent elements act
unipotently in every linear representation (Jordan decomposition is preserved by
homomorphisms of affine algebraic groups, Borel, *Linear Algebraic Groups*, §4.4),
specialised to the dynamic description of unipotent subgroups by a cocharacter
(Conrad, Gabber and Prasad, *Pseudo-reductive Groups*, Section 2.1). The proof below
does not use Jordan decomposition; it works with explicit matrices.

## Results

- `GeneralLinear.isNilpotent_sub_one_of_mem_blockUnipotentSubgroup`: for a weight
  function `e : n → ℤ` on a finite index set and a matrix `g` in the block identity-limit
  subgroup `blockUnipotentSubgroup A e` over any commutative ring `A`, the matrix `g - 1`
  is nilpotent. The membership equations say that the entry `(i, j)` of `N = g - 1`
  vanishes whenever `e i ≤ e j`. By induction on `m`, the entry `(i, j)` of `N ^ m`
  vanishes whenever `e i < e j + m`; with `M` the largest absolute value of a weight,
  `N ^ (2M + 1) = 0`.
- `Dynamic.isNilpotent_pointMatrix_sub_one_of_mem_unipotent`: for a cocharacter
  `χ : G_m → G`, a matrix representation `ρ` of `G` and a point `x` of the dynamic
  unipotent subgroup `unipotent χ` over an arbitrary test scheme, the point matrix of `x`
  minus one is nilpotent. The proof conjugates the composite cocharacter `χ ≫ ρ` into a
  diagonal cocharacter by `exists_matrix_innerIso_comp_eq_diagonalCocharacter`, pushes
  `x` forward along `ρ` and the inner isomorphism with `unipotent_le_comap`, identifies
  the dynamic unipotent subgroup of a diagonal cocharacter with the block identity-limit
  subgroup (`unipotent_diagonalCocharacter`, `mem_blockUnipotent`), and conjugates the
  nilpotence back.
- `Dynamic.isNilpotent_affineMatrix_sub_one`: the same nilpotence for the affine matrix of
  an affine point, transported along the injective ring map of the affine-sections
  isomorphism via `MatrixRepresentation.pointMatrix_eq_affineMatrix`.
- `Dynamic.isNilpotent_adjoint_sub_one_of_affineMatrix`: in finite Lie coordinates `c`,
  nilpotence of the adjoint matrix minus one gives nilpotence of `adjoint G A y - 1` on
  the Lie kernel, since `c.equiv` intertwines the adjoint action with multiplication by
  the adjoint matrix (`Lie.adjointRepresentation_affineAction`).
- `Dynamic.isNilpotent_adjoint_sub_one_of_mem_unipotent`: for `G` affine and locally of
  finite type over `k`, a rational point `g` of `unipotent χ` has nilpotent
  `adjoint G k (AffineWeil.sectionsCoeffEquiv k G g) - 1`. It combines the three
  previous results for the adjoint representation in the natural finite coordinates
  `Lie.finiteCoordinates G`.
- `Dynamic.isNilpotent_adjoint_sub_one_of_mem_rootSubgroup`: for a split torus `S` with a
  homomorphism `i : S → G`, a nonzero character `a` and a rational point `g` of
  `RelativeRoot.subgroup i a`, the same nilpotence holds. Because the lattice pairing of
  a split torus is perfect (`IsSplitTorus.isPerfPair_latticePairing`), some cocharacter
  `ν` pairs positively with `a`; then `RelativeRoot.subgroup_le_dynamicUnipotent_of_isDomain`
  places the root subgroup in the dynamic unipotent subgroup of `ν ≫ i`.

All hypotheses appear as binders of the theorems; no root system, reductivity or
smoothness assumption is used.
