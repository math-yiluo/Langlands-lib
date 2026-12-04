# The regular set of the unit group of a central division algebra is open

The module `Langlands.JacquetLanglands.DivisionRegularOpen` (namespace
`Langlands.JacquetLanglands`) proves the following. Let `F` be a nonarchimedean local field of
characteristic `0` and `D` a central division algebra over `F` with its module topology. Then the
regular units of `D` form an open subset of `Dˣ` (Mathlib's unit-group topology). Here
`IsRegular F D g'` (module `Langlands.JacquetLanglands.RegularElliptic`) means that the reduced
characteristic polynomial of `g'` is separable.

The proof goes through linear algebra: in characteristic `0`, a unit is regular exactly when its
first `d` powers are linearly independent, where `d` is the reduced degree of `D`. Linear
independence of finitely many vectors is an open condition, by a determinant criterion.

Together with the density of the regular set, this result supplies the dense open set `R` in
`sum_distribution_eq_zero_of_dense` (module `Langlands.JacquetLanglands.FiniteCharacterExtension`)
for `G = Dˣ`. A test function supported in `R` is exactly a test function with
`IsDivisionRegularSupported` (module `Langlands.JacquetLanglands.DivisionMatching`).

## Declarations

- `linearIndependent_iff_exists_det_ne_zero`: over a field `F`, a family `v : ι → V` (`ι` finite)
  is linearly independent if and only if there is an `F`-linear map `φ : V → (ι → F)` such that
  the square matrix with entries `φ (v i) j` has nonzero determinant.
- `reducedCharpoly_eq_minpoly_of_linearIndependent`: for a field `F`, a finite-dimensional central
  division algebra `D` over `F` of reduced degree `d` (`reducedDegree F D`), and `a ∈ D`: if the
  powers `a ^ i`, `i < d`, are linearly independent over `F`, then the reduced characteristic
  polynomial of `a` (`reducedCharpoly F D a`) equals its minimal polynomial over `F`.
- `isRegular_iff_linearIndependent_pow`: with the same `F` and `D`, and `F` of characteristic `0`,
  a unit `g'` of `D` satisfies `IsRegular F D g'` if and only if the powers `g' ^ i`, `i < d`, are
  linearly independent over `F`.
- `isOpen_setOf_linearIndependent_pow`: for a nonarchimedean local field `F`
  (`IsNonarchimedeanLocalField`), a finite-dimensional division algebra `D` over `F` with its module
  topology (`IsModuleTopology F D`), and `d : ℕ`, the set of `a ∈ D` whose powers `a ^ i`, `i < d`,
  are linearly independent over `F` is open in `D`.
- `isOpen_setOf_isRegular`: with `F` and `D` as in the previous item, `D` central over `F` and `F`
  of characteristic `0`, the set `{g' : Dˣ | IsRegular F D g'}` is open in `Dˣ`.

## Proofs

**Determinant criterion.** Suppose `v` is linearly independent. Then the map
`c ↦ ∑ i, c i • v i` from `ι → F` to `V` (`Fintype.linearCombination`) is injective, and so it has
a linear left inverse `φ` (`LinearMap.exists_leftInverse_of_injective`). Since `φ (v i)` is the
`i`-th standard basis vector, the matrix `(φ (v i) j)` is the identity, whose determinant is `1`.
Conversely, a matrix with nonzero determinant has linearly independent rows
(`Matrix.linearIndependent_rows_of_det_ne_zero`). The rows are the vectors `φ (v i)`, so `v` is
linearly independent (`LinearIndependent.of_comp`).

**Minimal polynomial.** The minimal polynomial `q` of `a` divides the reduced characteristic
polynomial `p`, because `p(a) = 0` (`CentralDivision.aeval_reducedCharpoly`). Both are monic, and
`p` has degree `d`. If `q` had degree `m < d`, then `q(a) = ∑_{i < d} q_i a^i = 0` would be a
linear relation among `a^0, …, a^(d-1)` with coefficient `q_m = 1` at `a^m`, contradicting
independence. So `deg q ≥ d = deg p`, and a monic divisor of no smaller degree is equal to the
polynomial (`Polynomial.eq_of_monic_of_dvd_of_natDegree_le`).

**Characterization of regular units.** If `g'` is regular, its reduced characteristic polynomial is
its minimal polynomial (`reducedCharpoly_eq_minpoly_of_separable`, module
`Langlands.JacquetLanglands.RegularElliptic`), which therefore has degree `d`. The powers below the
degree of the minimal polynomial are linearly independent (Mathlib's `linearIndependent_pow`).
Conversely, if the first `d` powers are independent, the reduced characteristic polynomial is the
minimal polynomial. The minimal polynomial is irreducible, and in characteristic `0` irreducible
polynomials are separable (`Irreducible.separable`, `F` being perfect).

**Openness.** By the determinant criterion, the set of `a` with independent first `d` powers is the
union, over all `F`-linear maps `φ : D → (Fin d → F)`, of the sets where
`det (φ (a ^ i) j) ≠ 0`. Each such set is open. The function `a ↦ det (φ (a ^ i) j)` is continuous:
`φ` is continuous for the module topology (`IsModuleTopology.continuous_of_linearMap`), powers are
continuous because `D` is a topological ring for the module topology (`isTopologicalRing`, module
`Langlands.JacquetLanglands.DivisionUnits`), and the determinant is continuous
(`Continuous.matrix_det`). The complement of a point is open in the Hausdorff field `F`
(`Langlands.BruhatTits.localField_t2Space`). The regular set of `Dˣ` is the preimage of this open
set under the continuous inclusion `Units.val : Dˣ → D`, by the characterization of regular units.
