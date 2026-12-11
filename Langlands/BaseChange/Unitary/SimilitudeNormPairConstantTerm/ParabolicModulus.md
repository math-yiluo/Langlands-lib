# The parabolic modulus on integral and unipotent Levi elements

For a standard Levi shape `P` of a similitude model `C`, the parabolic modulus
`C.parabolicModulus P m` is the modulus of conjugation by a Levi element `m` on the parabolic
radical `N_P`. This module shows that it is a character of the standard Levi, trivial on the
integral points of the Levi and on the Levi Borel radical `N ∩ M`. Triviality on `N ∩ M` is
what makes the normalized constant term of a function invariant under `N ∩ M` up to the
integral over `N_P`, as used in the module
`Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ConstantTerm`.

## Integral matrices

`UnramifiedUnitaryDatum.isOpen_coe_order`: the integral matrices form an open subset of
the matrix algebra, since each component ring of integers is open.

## Contracting diagonal similitudes

- `scalarDiagonal d`: the diagonal matrix with scalar entries `d i` in every component;
  `scalarDiagonal_apply`, `scalarDiagonal_mul_apply`, `mul_scalarDiagonal_apply`,
  `scalarDiagonal_mul`, `scalarDiagonal_one`; `conj_scalar` and `adjoint_scalarDiagonal`:
  scalars are fixed by the conjugation, and the adjoint of `scalarDiagonal d` is the
  scalar diagonal matrix with entries `d (rev i)`.
- `contractingExponent i = rev i - i` (`contractingExponent_add_rev`:
  `e i + e (rev i) = 0`; `exists_contractingExponent_sub`: for `i < j` the difference
  `e i - e j` is a positive even integer).
- `contractingUnit z`, `contractingDiagonal z`: the diagonal matrix with entries
  `z ^ (rev i - i)`, a unitary similitude of multiplier one in the diagonal torus `C.T`
  (`contractingUnit_mem`, `contractingDiagonal_mem_T`).
- `matrixUnit_contractingDiagonal_conj_apply`: conjugation by `contractingDiagonal z` scales
  the entry `(i, j)` by `z ^ (e i - e j)`.
- `tendsto_matrixUnit_contractingDiagonal_conj`: if the powers of a unit `y` tend to zero,
  then for every upper unitriangular `g` the conjugates of `g` by
  `contractingDiagonal (y ^ k)` tend to the identity matrix, since the off-diagonal entries
  above the diagonal are multiplied by positive powers of `y ^ k`.
- `eventually_contractingDiagonal_conj_mem_K`: hence such conjugates are eventually in the
  hyperspecial subgroup `C.K`, the integral matrices being an open neighbourhood of the
  identity.

## The parabolic modulus

- `parabolicModulus_mul`, `parabolicModulus_one`: the parabolic modulus is multiplicative,
  because conjugation is (`mulEquivHaarChar_trans`); `parabolicModulus_conj`: it is
  invariant under conjugation in the Levi.
- `parabolicRadicalHaar_level`: the Haar measure of the parabolic radical gives its integral
  points volume one.
- `parabolicModulus_eq_one_of_mem_K`: an integral Levi element preserves the integral
  points of `N_P` under conjugation, so its modulus is one.
- `parabolicModulus_eq_one_of_mem_leviBorelRadical`: if some unit `y` has powers tending to
  zero, then the modulus is one on `N ∩ M`. For `v ∈ N ∩ M`, a conjugate of `v` by a
  contracting diagonal similitude of the Levi is integral, and the modulus is invariant
  under conjugation.
- `map_parabolicConj_of_parabolicModulus_eq_one`: conjugation by a Levi element of modulus
  one preserves the Haar measure of `N_P` (`mulEquivHaarChar_smul_map`).
