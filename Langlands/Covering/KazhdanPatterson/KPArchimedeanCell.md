# Smoothness of cell vectors on covers of `GL_r` over `ℝ` and `ℂ`

The module `Langlands.Covering.KazhdanPatterson.KPArchimedeanCell` proves that the cell vectors of
`KPLocalCellVectors` built from a continuous character and a smooth compactly supported function on
matrices are smooth on a cover of `GL_r(F)`, `F = ℝ` or `ℂ` (an `RCLike` field). The result holds
under the hypotheses listed in the section "Smoothness of cell vectors" below: the cell data, the
lifts of the upper and lower unitriangular groups, and the condition that `H` contains the
`2n`-th powers of the elements over the diagonal torus. Without them it can fail (for `GL_1(ℝ)`
with `q` the identity, `H = N = N' = {1}` and `β(1) ≠ 0`, the cell vector is nonzero exactly at
the identity, hence not continuous). Smoothness of a function `Φ` on the cover `E` means here that
near every point `g` the function `y ↦ Φ(g y)` is a smooth function of the matrix `q y`. These
cell vectors give the archimedean adaptation of the construction in the proof of
Lemma I.3.1 of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), printed
p. 75): smooth bumps replace the characteristic functions of small open compact subgroups that the
proof uses at a non-archimedean place. All declarations are in the namespace `Langlands.KazhdanPatterson`.

Throughout, `q : E →* GL_r(F)` is a surjective homomorphism of topological groups that is a local
homeomorphism, with central kernel killed by `n ≠ 0`.

## Powers of elements with central commutator

- `mul_pow_mul_commutator_pow` (theorem, any group): if `c = x y x⁻¹ y⁻¹` is central, then
  `(x y)^m c^(m choose 2) = x^m y^m`.
- `mul_pow_two_mul_of_commutator_pow` (theorem): if moreover `c^n = 1`, then
  `(x y)^(2n) = x^(2n) y^(2n)`, because `n` divides `(2n choose 2) = n (2n - 1)`.

## The torus through `2n`-th powers

- `diagonalUnitsGL`: the diagonal torus of `GL_r(F)` parametrized by the units of `F^r`
  (`diagonalUnitsGL_val`, `diagonalUnitsGL_mem_range`); it is continuous (`continuous_diagonalUnitsGL`).
- `pow_two_mul_eq_of_projection_eq`, `torus_mul_pow_two_mul` (theorems): two elements of `E` with
  the same image have the same `2n`-th power, and elements over the diagonal torus satisfy
  `(x y)^(2n) = x^(2n) y^(2n)`.
- `torusPowerHom q hsurj hcen hpow`: the homomorphism `d ↦ x_d^(2n)` from `(F^r)ˣ` to `E`, `x_d`
  any element over the diagonal matrix of `d`; it lies over the diagonal matrix of `d^(2n)`
  (`projection_torusPowerHom`) and is continuous (`continuous_torusPowerHom`), as a homomorphic
  lift through the local homeomorphism `q` of a continuous homomorphism
  (`Covering.GenuineAutomorphic.continuous_lift_of_isLocalHomeomorph`).

## Smoothness of continuous characters

- `unitsSymm`: the inverse of the coercion `Rˣ → R` (the inverse of the open embedding
  `Units.val` as an open partial homeomorphism, arbitrary off the units; `unitsSymm_val`,
  `val_unitsSymm`); it is continuous on the units (`continuousOn_unitsSymm`).
- `contDiffOn_unitHom` (theorem): for a finite-dimensional real normed algebra `R` and a
  continuous homomorphism `χ : Rˣ → ℂˣ`, the function `x ↦ χ(x)` is smooth on the units of `R`.
  This is `LinearLieGroup.finiteDimensionalUnitHomSmooth` of the Library.

## Triangular matrices

- `exists_diagonalUnitsGL_diag`, `inv_diagonalUnitsGL_mul_mem_upperUnipotent` (theorems): the diagonal of an
  invertible upper triangular matrix `b` is a unit `d` of `F^r`, and `diag(d)⁻¹ b` is upper
  unitriangular.
- `upperTriangularSubgroup_isClosed` (theorem): the upper triangular subgroup is closed.
- `strictLowerPart`, `lowerUnitOf A`: the strictly lower triangular part of a matrix, and the
  lower unitriangular matrix `1 + (strictly lower part of A)`; `lowerUnitOf` is continuous
  (`continuous_lowerUnitOf`), equal to `1` at `0` (`lowerUnitOf_zero`) and to `1 + A` when `A` is
  strictly lower triangular (`lowerUnitOf_val_of_mem`).

## Smoothness of cell vectors

Let `IsKPCellData q H N N'` hold, with every upper unitriangular matrix lifted to `N`, the elements
of `E` near `1` over upper unitriangular matrices in `N`, a continuous section `lN` of `q` over the
lower unitriangular group with values in `N'`, and `x^(2n) ∈ H` whenever `q x` is diagonal. Let
`μ` be a continuous character of `H` and `β` a smooth compactly supported function on matrices;
`Φ = kpCellVector H N N' μ (β ∘ q)`.

- `kpCellVector_torus_mul_mul` (theorem): the value of a cell vector at `τ u l`, `τ` over the
  diagonal torus, `u ∈ N`, `l ∈ N'`, is `μ(τ) φ(l)` if `τ ∈ H` and `0` otherwise.
- `contDiff_ofReal_mul_of_tsupport_subset` (theorem): `b · G` is smooth when `b` is smooth and
  real valued and `G` is smooth on an open set containing the closed support of `b`.
- `exists_contDiff_kpCellVector_slice_of_mul_mul` (theorem): at a point `τ u₀ m` with `q(τ)`
  diagonal, `u₀ ∈ N` and `m ∈ N'` (a point above the open Bruhat cell `B(F) N⁻(F)`; `τ` need not
  lie in `H`), `y ↦ Φ(τ u₀ m y)` is near `1` a smooth function of `q y`. Write
  `A = q y` and factor `q(m) A q(m)⁻¹ = (1 + X)(1 + Z)` as in `exists_upper_lower_near_one`; let `δ`
  be the diagonal of `1 + X` and `ρ(δ)` its smooth `2n`-th root (`exists_root_near_one`). With
  `h = torusPowerHom(ρ(δ)) ∈ H` and `l₁ = lN(1 + Z)`, one has
  `τ u₀ m y = (τ h) (h⁻¹ u₀ h u) (l₁ m)` with `u ∈ N`, so the value is `μ(τ) μ(h) β(q(l₁ m))`
  (or `0` if `τ ∉ H`). Here `μ ∘ torusPowerHom` is smooth by `contDiffOn_unitHom`; a bump function
  equal to `1` near `1` makes the function smooth everywhere.
- `exists_contDiff_kpCellVector_slice` (theorem): **smoothness of cell vectors.** For every `g`
  there is a smooth `k` with `Φ(g y) = k(q y)` for `y` near `1`. Let
  `C = B(F) · lowerUnitOf(tsupport β)`, where the closed support `tsupport β` is compact; `C` is
  closed (a closed subgroup times a compact set). If `q g ∉ C`, then `Φ` vanishes near `g`: a
  nonzero value at `g y` gives `g y = h u l` with `β(q l) ≠ 0`, so `q(g y) ∈ C`. If `q g ∈ C`,
  write `q g = b · lowerUnitOf(A)` with `b ∈ B(F)` and `A ∈ tsupport β`; lifting the unipotent part
  of `b` to `u ∈ N` and `lowerUnitOf(A)` to `m ∈ N'` gives `g = τ u m` with `q(τ) = diag(b)`
  diagonal, and the previous theorem applies. Its slice formula gives the zero function near `g`
  when `τ ∉ H` (by `kpCellVector_torus_mul_mul`, since `τ h ∉ H` for `h ∈ H`).

## Local cell factors

- `isKPCellData_lift` (theorem): for a homomorphic lift `ũ` of the upper unitriangular group, a
  subgroup `H` over the diagonal torus normalizing `ũ(N(F))`, and `w` such that `q(w)⁻¹ u q(w)` is
  lower unitriangular for every upper unitriangular `u`, `IsKPCellData q H ũ(N(F)) (w⁻¹ ũ(N(F)) w)`
  holds.
- `exists_contDiff_cellFactor_slice` (theorem): **smoothness of local cell factors over `ℝ` and
  `ℂ`.** If moreover `q(w) l q(w)⁻¹` is upper unitriangular for every lower unitriangular `l`
  (besides `q(w)⁻¹ u q(w)` lower unitriangular for every upper unitriangular `u`) and `x^(2n) ∈ H`
  whenever `q x` is diagonal, then for a continuous character `μ` of
  `H`, a smooth compactly supported `β`, and all `e`, `g`, the function
  `y ↦ Φ(e⁻¹ g y w)` with `Φ = kpCellVector H ũ(N(F)) (w⁻¹ ũ(N(F)) w) μ (β ∘ q)` is near `1` a
  smooth function of `q y`. The lift `ũ` is continuous, which gives the local and section
  hypotheses above, and `Φ(e⁻¹ g y w) = Φ((e⁻¹ g w)(w⁻¹ y w))` with
  `q(w⁻¹ y w) = q(w)⁻¹ q(y) q(w)`, so the slice of `Φ` at `e⁻¹ g w` gives the required one.
