# The degree of an invertible matrix over a local division algebra

Let `K` be a nonarchimedean local field and `D` a finite-dimensional central division algebra
over `K` of reduced degree `d = CentralSimple.reducedDegree K D`, with valuation ring
`𝒪_D = lattice K D 0`, uniformizer `ϖ = uniformizer K D` and order `ordD`. On the column space
`D^m = Fin m → D` matrices act on the left, `Λ_s = stdLattice K D m s` are the standard lattices
and `δ_s = stdDiag K D m s = diag(ϖ^⌊(s+a)/m⌋)` the diagonal matrices with `δ_s Λ_0 = Λ_s`, as
in `Langlands.Algebra.DivisionColumnLattices`.

The module constructs the degree `GL_m(D) → ℤ`, the order of the reduced norm, without using
reduced norms of matrices: it takes the `K`-linear determinant `colDet g` of `v ↦ g v` on `D^m`
and divides its order by `d`. Over a splitting field `colDet g` is the `d`-th power of the
reduced norm of `g` (the column space is one of the `m` equal columns of the matrix algebra,
whose regular determinant is the `md`-th power of the reduced norm); the module does not prove
or use this description. Instead it proves the properties that characterize the degree:
additivity, `matDeg δ_s = s`, and vanishing on the stabilizer of `Λ_0`. The last one rests on a
`K`-basis of `D` that is an `𝒪_K`-basis of `𝒪_D`, in which matrices over `𝒪_D` have integral
`K`-linear matrices.

## Statements

All declarations are in the namespace `Langlands.CentralDivision`.

The order of the local field:

- `ordK K a = -log v(a)`: the normalized order of `a ∈ K`, through the discrete value group
  `IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt` (it is `0` at `0`).
- `ordK_mul` (nonzero factors), `ordK_one`, `ordK_prod` (nonzero factors).
- `ordK_nonneg`: a nonzero `a` with `v(a) ≤ 1` has `0 ≤ ordK a`;
  `ordK_eq_zero_of_mul_eq_one`: if `a b = 1` and both are integral, then `ordK a = 0`.
- `valuation_det_le_one`: a square matrix over `K` with integral entries has integral
  determinant.
- `ordK_norm`: `ordK (N_{D/K} x) = d · ordD x` for `x : D`, where `N_{D/K} = Algebra.norm K`.

The column determinant (for any `K`-algebra `D` that is a division ring):

- `mulVecLinK g`: the `K`-linear map `v ↦ g v` on `D^m` (`mulVecLinK_apply`).
- `colDet K D m : Matrix (Fin m) (Fin m) D →* K`, `colDet g = det_K (v ↦ g v)`
  (`colDet_apply`); it is a monoid homomorphism.
- `colDet_diagonal`: `colDet (diagonal x) = ∏ a, N_{D/K} (x a)` (for `D` finite-dimensional).
- `colDet_ne_zero`: `colDet g ≠ 0` for a unit `g`.

The integral basis (for the integer lattice `localDivisionIntegerLattice K D = 𝒪_D` as an
`𝒪_K`-module, `𝒪_K = 𝒪[K]`):

- `localDivisionIntegerLattice_isTorsionFree`: `𝒪_D` is a torsion-free `𝒪_K`-module.
- `IntegralIndex K D` (a finite type with decidable equality) and `integerLatticeBasis K D`: an
  `𝒪_K`-basis of `𝒪_D`.
- `linearIndependent_integerLatticeBasis`, `span_integerLatticeBasis`: the basis vectors are
  `K`-linearly independent and span `D`; `integralBasis K D` is the resulting `K`-basis of `D`
  (`integralBasis_apply`).
- `integralBasis_mem_lattice_zero`: its vectors lie in `𝒪_D`;
  `valuation_integralBasis_repr_le_one`: the coordinates of an element of `𝒪_D` are integral.
- `valuation_colDet_le_one`: a matrix with all entries in `𝒪_D` has integral `colDet`.

The column order and the degree:

- `colOrd K D m g = ordK (colDet g)` for a unit `g`; `colOrd_mul`, `colOrd_one`, `colOrd_inv`.
- `colOrd_stdDiag`: `colOrd δ_s = d · s` (for `0 < m`).
- `single_one_mem_stdLattice_zero`: the standard basis vectors lie in `Λ_0`;
  `entry_mem_lattice_zero`: a matrix with `g Λ_0 ≤ Λ_0` has all entries in `𝒪_D`.
- `colOrd_eq_zero_of_mem_latStab`: `colOrd g = 0` if `g` stabilizes `Λ_0`.
- `colOrdDvdSubgroup K D m`: the subgroup of units whose column order is divisible by `d`;
  `reducedDegree_dvd_colOrd`: `d` divides `colOrd g` for every unit `g` (for `0 < m`).
- `matDeg K D m g = colOrd g / d`, with `matDeg_mul`, `matDeg_inv` (for `0 < m`),
  `matDeg_one`, `matDeg_stdDiag`: `matDeg δ_s = s` (for `0 < m`), and
  `matDeg_eq_zero_of_mem_latStab`: `matDeg g = 0` if `g` stabilizes `Λ_0`.
- `matDeg_eq_of_latMap_eq`: if `g Λ_0 = h Λ_s` then `matDeg g = matDeg h + s` (for `0 < m`).

## Proof

`ordK` lemmas: `log` is additive on nonzero elements of `ℤᵐ⁰` (`WithZero.log_mul`) and
monotone (`WithZero.log_le_log`), and the value-group isomorphism is multiplicative and
order-preserving. `valuation_det_le_one` lifts the matrix to the subring `𝒪[K]` and uses
`RingHom.map_det`. `ordK_norm` is `v(N x) = v_D(x)^d` (`localReducedNormIntValuation_pow`),
transported to `ℤᵐ⁰`, with `WithZero.log_pow`.

`colDet`: `(g h) v = g (h v)` (`mulVec_mulVec`) makes `mulVecLinK` multiplicative, and
`LinearMap.det` is a monoid homomorphism. For a diagonal matrix, `v ↦ diag(x) v` is the product
map of the left multiplications by `x a`, and `LinearMap.det_pi` gives the product of their
determinants, which are the norms `N_{D/K}(x a)` (`Algebra.norm_apply`). A unit is sent to a
unit of `K`.

Integral basis: `𝒪_D` is finite over `𝒪_K` (`localDivisionIntegerLattice_finite`) and
torsion-free (`r x = 0` in `D` with `r ≠ 0` forces `x = 0`), hence free because `𝒪_K` is a
discrete valuation ring (`Module.free_of_finite_type_torsion_free'`). `𝒪_K`-linear independence
of the basis vectors in `D` is `K`-linear independence because `K` is the fraction field of
`𝒪_K` (`LinearIndependent.iff_fractionRing`); they span `D` over `K` because `𝒪_D` does
(`localDivisionIntegerLattice_span`). An element of `𝒪_D` is `∑ c_j b_j` with `c_j ∈ 𝒪_K`, and
uniqueness of coordinates identifies its `K`-coordinates with the `c_j`.

`valuation_colDet_le_one`: compute the determinant in the product basis
`Pi.basis (fun _ => integralBasis K D)` of `D^m`. The basis vector indexed by `(b, j)` is the
column `e_b · β_j`, its image is the column `(g a b · β_j)_a`, and the `(a, i)`-coordinate is the
`i`-th coordinate of `g a b · β_j ∈ 𝒪_D`, which is integral. So the matrix of `v ↦ g v` has
integral entries and `valuation_det_le_one` applies (`LinearMap.det_toMatrix`).

`colOrd_stdDiag`: `colDet δ_s = ∏_a N(ϖ^{e_a})` with `e_a = ⌊(s+a)/m⌋`, so
`colOrd δ_s = ∑_a d · ordD(ϖ^{e_a}) = d ∑_a e_a = d s` (`ordD_uniformizer_zpow`, `sum_stdExp`).

`colOrd_eq_zero_of_mem_latStab`: the column `g e_b` lies in `g Λ_0 = Λ_0`, and its `a`-th entry
is `g a b`; so `g` and `g⁻¹` have entries in `𝒪_D`, their column determinants are integral with
product `1`, and `ordK_eq_zero_of_mul_eq_one` applies.

`reducedDegree_dvd_colOrd`: the generators `δ_s` (order `d s`) and the stabilizer of `Λ_0`
(order `0`) of `stdGen K D m` lie in `colOrdDvdSubgroup`, and `stdGen K D m` is the whole unit
group (`stdGen_eq_top`). Then `matDeg` is additive by exact division
(`Int.add_ediv_of_dvd_left`), and `matDeg δ_s = d s / d = s`.

`matDeg_eq_of_latMap_eq`: `g Λ_0 = h Λ_s = h δ_s Λ_0`, so `(h δ_s)⁻¹ g` stabilizes `Λ_0` and has
degree `0 = -(matDeg h + s) + matDeg g`.
