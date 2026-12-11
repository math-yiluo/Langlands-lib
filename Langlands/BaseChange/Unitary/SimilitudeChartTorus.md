# Multipliers and Cartan orders of the radical and of the torus norm

The module `Langlands.BaseChange.Unitary.SimilitudeChartTorus` computes the multipliers of
the upper unitriangular radical and of the torus norm of unramified similitude data. It
proves that the coefficient action is continuous, so that the torus norm preserves the
hyperspecial level, and deduces that the torus norm respects Cartan orders. From these it
proves five clauses of `ChartSatakeComparison` for a `SimilitudeChartDatum`.

These are the facts on the Borel subgroup and the norm map of the diagonal torus behind
the description of the Hecke algebras of the similitude groups with constrained multiplier
in Kottwitz 1986 §4 (pp. 249–250) and Clozel 1990 §6.1 (printed pp. 282–285). The Lean
proofs are direct computations from the Library definitions.

## Similitude models

- `SimilitudeModel.multiplier_eq_one_of_mem_N`: for `n ≠ 0`, a point `u` of the upper
  unitriangular radical `C.N` has multiplier one. At each index `w`, the scalar of `ν(u)` is
  the `(0, 0)` entry of `u u*` (`matrixUnit_mul_adjoint_at`). The adjoint has entry
  `c_w(u_{bar w}(rev k, rev 0))` at `(k, 0)` (`adjoint_apply_coord`). For `k > 0` this entry
  lies below the diagonal, so it vanishes, and for `k = 0` it is one. The scalar map is
  injective since it is a closed embedding.
- `SimilitudeModel.diagonalOrd t` is the family of orders
  `ord_w((t)_{jj}(w))` of the diagonal entries of a diagonal similitude `t : C.T`, for an
  index `w` and a row `j`. For a `SimilitudeChartDatum` the Cartan cocharacters
  `cartanOrd₀`, `cartanOrdₑ` are these families factor by factor.
- `hasCompactPowers_iff`, `mem_order_iff_hasCompactPowers`: a coefficient is integral at
  every index exactly when its powers lie in a compact set (`HasCompactPowers`), and a matrix
  lies in the integral order exactly when every entry, as a coefficient, has this property.
- `linearMatrix_mul_apply_diag`, `linearMatrix_mul_inv_apply_diag`,
  `linearMatrix_apply_diag_ne_zero`: diagonal entries of products of diagonal similitudes
  multiply, and they are invertible.
- `diagonalOrd_mul`, `diagonalOrd_inv`: `diagonalOrd` is a homomorphism to the additive group
  of integer families.
- `mem_K_iff_diagonalOrd_eq_zero`: for `S` a Hausdorff topological ring and `n ≠ 0`, a
  diagonal similitude lies in the hyperspecial level `C.K` exactly when all of its diagonal
  orders are zero. An element `x` with `x y = 1` lies, together with `y`, in the integer
  ring exactly when `ord x = 0`.

## Unramified similitude data

- `UnramifiedSimilitudeDatum.multiplier_torusNorm`: the multiplier of the torus norm
  `D.torusNorm t` is the determinant norm `D.scalarNorm` of the multiplier of `t`. The base
  change of `D.torusNorm t` is the ordered cyclic norm of `t` (`baseChange_torusNorm`), whose
  multiplier is the embedded scalar norm (`norm_multiplier`). The algebra map from the base
  field to the cyclic algebra is injective.
- `upperCoefficientAlgebra` is the algebra structure of the upper coefficients `D.upper.M`
  over the base field `F` through the scalar map from the cyclic algebra.
- `continuous_coefficientAction`: the coefficient action `D.coefficientAction` is
  continuous. The tensor coordinates `L ⊗[F] M ≃ D.upper.M` are `F`-linear, so `D.upper.M`
  is finite-dimensional over `F`. Each of its factors is a Hausdorff local field on which
  `F` acts continuously, so the product topology is the module topology over `F`
  (`isModuleTopologyOfFiniteDimensional`, with the normed structure
  `LocalGalois.localNormedField F`). The coefficient action is `F`-linear because the
  generator fixes `F`, hence continuous.
- `action_mem_K`: the cyclic action preserves the upper hyperspecial level. It acts on
  matrix entries by the coefficient action, and a continuous ring automorphism preserves
  the property of having powers in a compact set.
- `norm_mem_K`: the ordered cyclic norm `D.norm` preserves the upper hyperspecial level.
- `mem_K_of_baseChange_mem_K`: scalar extension reflects membership in the hyperspecial
  level. The coefficient extension is a closed embedding, so preimages of compact sets are
  compact.
- `torusNorm_mem_K`: the torus norm maps diagonal points of the upper hyperspecial level to
  points of the base hyperspecial level.
- `diagonalOrd_torusNorm_eq`: diagonal similitudes `t, u` with the same diagonal orders have
  torus norms with the same diagonal orders. Indeed `t⁻¹ u` lies in the upper level, so its
  torus norm lies in the base level and has diagonal orders zero.

## The chart clauses

For a `SimilitudeChartDatum D` with `n ≠ 0`:

- `ν₀_radicalι₀`, `νₑ_radicalιₑ`: the ordinary and extension product radicals have
  multiplier one. These are the clauses `∀ u, D.ν₀ (D.radicalι₀ u) = 1` and
  `∀ u, D.νₑ (D.radicalιₑ u) = 1` of `ChartSatakeComparison`.
- `ν₀_torusNorm`: `D.ν₀ (D.torusι₀ (D.torusNorm t)) = D.scalarNorm (D.νₑ (D.torusιₑ t))`.
- `torusι₀_torusNorm_mem_J₀`: if `D.torusιₑ t` lies in the chart `D.Jₑ c`, then
  `D.torusι₀ (D.torusNorm t)` lies in `D.J₀ c`. The multiplier of `D.torusιₑ t` lies in
  `D.Qₑ c`, and the scalar norm maps `D.Qₑ c` into `D.Q₀ c` (`map_scalarNorm_Qₑ_le`).
- `cartanOrd₀_torusNorm_eq`: if `D.cartanOrdₑ t = D.cartanOrdₑ u`, then
  `D.cartanOrd₀ (D.torusNorm t) = D.cartanOrd₀ (D.torusNorm u)`.

`ν₀_torusNorm`, `torusι₀_torusNorm_mem_J₀` and `cartanOrd₀_torusNorm_eq` are clauses 9 to 11
of `ChartSatakeComparison` (in the order of its definition), and the two radical statements
are clauses 7 and 8.
